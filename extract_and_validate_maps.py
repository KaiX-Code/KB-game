#!/usr/bin/env python3
"""
Tilemap JSON Validator, Audit Tool, Base64 Extractor & Manifest Generator.

Features:
1. Validates JSON completeness and detects truncation or 0-byte empty files.
2. Classifies map JSONs (TileLab, architectural, or simple grid/tiles/data),
   `.rules.json` files (including `*_rules.json`), and `floors.manifest.json`.
3. Extracts embedded Base64 `imageData` from each tileset into separate image
   files inside `assets/tilesets/` (preserving exact decoded image bytes), or
   relinks matching PNGs already present in `--assets-dir`.
4. Replaces `imageData` with relative `image` file paths (POSIX forward slashes)
   while keeping all map layers, metadata, dimensions, coordinates, and tileset
   geometry strictly unchanged.
5. Verifies layout integrity using a SHA-256 fingerprint before and after
   rewriting, writes a `.bak` backup, and performs atomic JSON replacement.
6. Audits a directory (flagging skipped subfolder JSONs, stray embedded map keys
   in rules files, and duplicate floor numbers) and verifies tileset image refs.
7. Writes `floors.manifest.json` (`--write-manifest`) pairing all map JSONs
   with companion rules files using tileset-ID, coordinate-bounds, normalized
   stem, and floor-number matching.

Usage examples:
  python extract_and_validate_maps.py --audit-only --dir . --assets-dir assets/tilesets --expected 10 --write-manifest
  python extract_and_validate_maps.py --audit-only --dir . --recursive --write-manifest
  python extract_and_validate_maps.py groundfloormap.json --dir . --assets-dir assets/tilesets --write-manifest
"""

from __future__ import annotations

import argparse
import base64
import binascii
import copy
import hashlib
import json
import os
import re
import shutil
import struct
import sys
import unicodedata
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


DATA_URI_RE = re.compile(
    r"^data:(?P<mime>image/[a-zA-Z0-9.+-]+)(?:;[a-zA-Z0-9=+-]+)*;base64,(?P<payload>.*)$",
    re.DOTALL | re.IGNORECASE,
)

MIME_TO_EXT: Dict[str, str] = {
    "image/png": ".png",
    "image/jpeg": ".jpg",
    "image/jpg": ".jpg",
    "image/webp": ".webp",
    "image/gif": ".gif",
    "image/bmp": ".bmp",
    "image/svg+xml": ".svg",
    "image/avif": ".avif",
}

IMAGE_EXTENSIONS = {".png", ".jpg", ".jpeg", ".webp", ".gif", ".bmp", ".svg", ".avif"}

RULE_KEYS = {
    "tileCategories",
    "coordOverrides",
    "npcDialogues",
    "collectibles",
    "barrelPuzzles",
    "barrelPuzzle",
    "resetTargets",
    "defaultBackgroundCategory",
    "defaultForegroundCategory",
    "npcRule",
    "obstacleRule",
    "customSpawn",
}

EMBEDDED_MAP_KEYS = {
    "app",
    "version",
    "metadata",
    "tilesets",
    "layers",
    "tileGrid",
    "coordinateSystem",
    "grid",
    "tiles",
    "data",
}

TILE_KEY_RE = re.compile(r"^([^:]+):(-?\d+):(-?\d+)$")
COORD_KEY_RE = re.compile(r"^(-?\d+)\s*,\s*(-?\d+)$")

IGNORED_SUBDIRS = {"assets", "tilesets", "node_modules", ".git", "__pycache__"}


# -----------------------------------------------------------------------------
# Basic Helpers
# -----------------------------------------------------------------------------
def safe_int(val: Any) -> Optional[int]:
    if val is None or isinstance(val, bool) or val == "":
        return None
    try:
        if isinstance(val, float) and not val.is_integer():
            return None
        return int(val)
    except (TypeError, ValueError):
        return None


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def normalize_ts_id(raw_id: Any) -> str:
    s = str(raw_id if raw_id is not None else "").strip()
    return str(int(s)) if s.isdigit() else s


def sanitize_filename_part(name: str, fallback: str = "item") -> str:
    normalized = unicodedata.normalize("NFKC", str(name or "")).strip()
    cleaned = re.sub(r"[^a-zA-Z0-9._-]+", "_", normalized).strip("._-")
    return cleaned or fallback


def strip_map_extension(filename: str) -> str:
    base = str(filename or "").replace("\\", "/").split("/")[-1]
    base = re.sub(r"\.tilemap\.json$", "", base, flags=re.IGNORECASE)
    base = re.sub(r"\.rules\.json$", "", base, flags=re.IGNORECASE)
    base = re.sub(r"\.json$", "", base, flags=re.IGNORECASE)
    return base


def normalize_match_key(name: str) -> str:
    base = str(name or "").replace("\\", "/").split("/")[-1]
    stem = os.path.splitext(base)[0]
    stem = unicodedata.normalize("NFKC", stem).lower()
    return re.sub(r"[^a-z0-9]+", "", stem)


def normalize_floor_match_stem(filename: str) -> str:
    stem = strip_map_extension(filename).lower()
    stem = re.sub(r"[._-]?(?:rules|rule|config|cfg)$", "", stem)
    stem = re.sub(r"[._-]?(?:tilemap|floormap|map)$", "", stem)
    return re.sub(r"[^a-z0-9]+", "", stem)


def ordinal_floor_label(num: int) -> str:
    if num == 0:
        return "Ground Floor"
    if num < 0:
        return f"Basement {abs(num)}"
    a = abs(num)
    if 11 <= (a % 100) <= 13:
        suffix = "th"
    else:
        suffix = {1: "st", 2: "nd", 3: "rd"}.get(a % 10, "th")
    return f"{num}{suffix} Floor"


def infer_floor_info(filename: str, fallback_num: int = 1) -> Tuple[str, int, str]:
    stem = strip_map_extension(filename)
    lower = stem.lower()
    if "ground" in lower or lower in {"gf", "lobby"}:
        return "ground", 0, "Ground Floor"

    m = re.search(r"(?:^|[^a-z])(?:basement|bsmt|b)[\s_-]*([1-9]\d*)(?:$|[^0-9])", lower)
    if m:
        n = -int(m.group(1))
        return f"floor-b{m.group(1)}", n, ordinal_floor_label(n)

    m = re.search(r"(?:^|[^0-9])(\d+)(?:st|nd|rd|th)(?:[\s_-]*(?:floor|fl|lvl|level))?(?:$|[^a-z0-9])", lower)
    if m:
        n = int(m.group(1))
        return f"floor-{n}", n, ordinal_floor_label(n)

    m = re.search(r"(?:floor|level|lvl|fl)[\s_-]*(\d+)(?:$|[^a-z0-9.])", lower)
    if m:
        n = int(m.group(1))
        return f"floor-{n}", n, ordinal_floor_label(n)

    slug = re.sub(r"[^a-z0-9]+", "-", lower).strip("-") or f"floor-{fallback_num}"
    label = re.sub(r"[_-]+", " ", stem).strip().title() or ordinal_floor_label(fallback_num)
    return slug, fallback_num, label


def make_relative_posix_ref(base_dir: Path, target_path: Path) -> str:
    try:
        rel = os.path.relpath(target_path.resolve(), base_dir.resolve())
        return rel.replace("\\", "/")
    except ValueError:
        return target_path.name


# -----------------------------------------------------------------------------
# JSON Loading & Fingerprinting
# -----------------------------------------------------------------------------
def load_and_validate_json(path: Path) -> Tuple[Any, Optional[str]]:
    if not path.exists():
        return None, "File does not exist"
    try:
        size = path.stat().st_size
    except OSError as exc:
        return None, f"Stat error: {exc}"
    if size == 0:
        return None, "EMPTY FILE (0 bytes)"
    try:
        text = path.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError as exc:
        return None, f"UTF-8 decode error: {exc}"
    except OSError as exc:
        return None, f"Read error: {exc}"
    if not text.strip():
        return None, "WHITESPACE ONLY"
    try:
        return json.loads(text), None
    except json.JSONDecodeError as exc:
        return None, f"Invalid JSON at line {exc.lineno}, col {exc.colno}: {exc.msg}"


def compute_layout_fingerprint(data: Any) -> str:
    """Hash all non-image map data (layers, coords, metadata, tileset geometry)."""
    cloned = copy.deepcopy(data)
    if isinstance(cloned, dict):
        ts_container = cloned.get("tilesets")
        if isinstance(ts_container, list):
            for ts in ts_container:
                if isinstance(ts, dict):
                    ts.pop("imageData", None)
                    ts.pop("image", None)
        elif isinstance(ts_container, dict):
            for ts in ts_container.values():
                if isinstance(ts, dict):
                    ts.pop("imageData", None)
                    ts.pop("image", None)
    canonical = json.dumps(cloned, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return sha256_bytes(canonical.encode("utf-8"))


def extract_map_fingerprint(data: Dict[str, Any]) -> Dict[str, Any]:
    """Extract map dimensions and declared/used tileset IDs for exact rules pairing."""
    declared: set[str] = set()
    used: set[str] = set()
    meta = data.get("metadata") if isinstance(data.get("metadata"), dict) else {}
    grid = data.get("tileGrid") if isinstance(data.get("tileGrid"), dict) else {}
    coord = data.get("coordinateSystem") if isinstance(data.get("coordinateSystem"), dict) else {}

    width = safe_int(meta.get("width") or data.get("width") or grid.get("width") or coord.get("mapWidthInTiles")) or 0
    height = safe_int(meta.get("height") or data.get("height") or grid.get("height") or coord.get("mapHeightInTiles")) or 0

    raw_ts = data.get("tilesets")
    ts_order: List[str] = []
    if isinstance(raw_ts, list):
        for idx, ts in enumerate(raw_ts):
            if isinstance(ts, dict):
                tid = normalize_ts_id(ts.get("id", idx + 1))
                declared.add(tid)
                ts_order.append(tid)
    elif isinstance(raw_ts, dict):
        for k, ts in raw_ts.items():
            if isinstance(ts, dict):
                tid = normalize_ts_id(ts.get("id", k))
                declared.add(tid)
                ts_order.append(tid)

    def note_cell(cell: Any) -> None:
        if isinstance(cell, str):
            m = TILE_KEY_RE.match(cell.strip())
            if m and m.group(1) != "arch":
                used.add(normalize_ts_id(m.group(1)))
        elif isinstance(cell, dict):
            nested = cell.get("tile")
            if nested is not None:
                note_cell(nested)
            sp = cell.get("sprite") or cell.get("spriteKey")
            if isinstance(sp, str):
                note_cell(sp)
            tid = cell.get("tilesetId") or cell.get("tileset") or cell.get("ts") or cell.get("tsId")
            if tid is None and cell.get("tilesetIndex") is not None:
                tidx = safe_int(cell.get("tilesetIndex"))
                if tidx is not None and 0 <= tidx < len(ts_order):
                    tid = ts_order[tidx]
            if tid is not None and str(tid) != "arch":
                used.add(normalize_ts_id(tid))

    layers = data.get("layers")
    if isinstance(layers, list):
        for layer in layers:
            if not isinstance(layer, dict):
                continue
            src = layer.get("tiles")
            if src is None:
                src = layer.get("data")
            if src is None:
                src = layer.get("grid")
            if src is None:
                src = layer.get("cells")
            if isinstance(src, list):
                first_non_null = next((it for it in src if it is not None), None)
                if isinstance(first_non_null, list):
                    height = max(height, len(src))
                    for row_arr in src:
                        if isinstance(row_arr, list):
                            width = max(width, len(row_arr))
                            for c in row_arr:
                                note_cell(c)
                else:
                    for item in src:
                        note_cell(item)
                        if isinstance(item, dict) and ("x" in item and "y" in item) and layer.get("sparse") is not False:
                            ix = safe_int(item.get("gx", item.get("x")))
                            iy = safe_int(item.get("gy", item.get("y")))
                            iw = max(1, safe_int(item.get("w", item.get("width"))) or 1)
                            ih = max(1, safe_int(item.get("h", item.get("height"))) or 1)
                            if ix is not None and iy is not None and any(k in item for k in ("col", "row", "tx", "ty", "tileX", "tileY", "gx")):
                                width = max(width, ix + iw)
                                height = max(height, iy + ih)
            elif isinstance(src, dict):
                for ck, c in src.items():
                    m = COORD_KEY_RE.match(str(ck).strip())
                    if m:
                        width = max(width, int(m.group(1)) + 1)
                        height = max(height, int(m.group(2)) + 1)
                    note_cell(c)
    else:
        grid_arr = data.get("grid") or data.get("tiles") or data.get("data")
        if isinstance(grid_arr, list) and grid_arr and isinstance(grid_arr[0], list):
            height = max(height, len(grid_arr))
            width = max(width, max((len(r) for r in grid_arr if isinstance(r, list)), default=0))

    sort_key = lambda s: (0, int(s)) if s.isdigit() else (1, s)
    return {
        "used_ts": sorted(used, key=sort_key),
        "declared_ts": sorted(declared, key=sort_key),
        "width": max(1, width) if width else 0,
        "height": max(1, height) if height else 0,
    }


def extract_rules_fingerprint(data: Dict[str, Any]) -> Dict[str, Any]:
    """Extract tileset IDs and coordinate bounds referenced inside a `.rules.json` file."""
    r = data.get("rules") if isinstance(data.get("rules"), dict) else data
    if not isinstance(r, dict):
        return {"ts_ids": [], "coords": [], "max_x": -1, "max_y": -1}

    ts_ids: set[str] = set()
    tile_cats = r.get("tileCategories")
    if isinstance(tile_cats, dict):
        for key in tile_cats.keys():
            m = TILE_KEY_RE.match(str(key).strip())
            if m and m.group(1) != "arch":
                ts_ids.add(normalize_ts_id(m.group(1)))

    coords: List[Tuple[int, int]] = []

    def push_pt(pt: Any) -> None:
        if isinstance(pt, dict):
            px = safe_int(pt.get("x"))
            py = safe_int(pt.get("y"))
            if px is not None and py is not None:
                coords.append((px, py))

    push_pt(r.get("customSpawn"))
    for dict_key in ("coordOverrides", "npcDialogues", "collectibles", "resetTargets"):
        d = r.get(dict_key)
        if isinstance(d, dict):
            for ck in d.keys():
                m = COORD_KEY_RE.match(str(ck).strip())
                if m:
                    coords.append((int(m.group(1)), int(m.group(2))))

    puzzles = r.get("barrelPuzzles") if isinstance(r.get("barrelPuzzles"), list) else ([r["barrelPuzzle"]] if isinstance(r.get("barrelPuzzle"), dict) else [])
    for a in puzzles:
        if not isinstance(a, dict):
            continue
        push_pt(a.get("barrelStart"))
        push_pt(a.get("targetTile"))
        zt = a.get("zoneTiles")
        if isinstance(zt, dict):
            for ck, flag in zt.items():
                if not flag:
                    continue
                m = COORD_KEY_RE.match(str(ck).strip())
                if m:
                    coords.append((int(m.group(1)), int(m.group(2))))
        elif isinstance(zt, list):
            for it in zt:
                if isinstance(it, str):
                    m = COORD_KEY_RE.match(it.strip())
                    if m:
                        coords.append((int(m.group(1)), int(m.group(2))))
                else:
                    push_pt(it)

    sort_key = lambda s: (0, int(s)) if s.isdigit() else (1, s)
    return {
        "ts_ids": sorted(ts_ids, key=sort_key),
        "coords": coords,
        "max_x": max((x for x, _ in coords), default=-1),
        "max_y": max((y for _, y in coords), default=-1),
    }


def evaluate_map_rule_fit(map_fp: Dict[str, Any], rule_fp: Dict[str, Any]) -> Dict[str, Any]:
    """Check whether a rules file matches a map's tileset IDs and bounds."""
    map_ts = set(map_fp["used_ts"] or map_fp["declared_ts"])
    all_ts = map_ts | set(map_fp["declared_ts"])
    rule_ts = rule_fp["ts_ids"]
    ts_matches = sum(1 for t in rule_ts if t in all_ts)
    has_ts_cmp = bool(rule_ts and map_ts)
    ts_mismatch = has_ts_cmp and ts_matches == 0

    w, h = map_fp["width"], map_fp["height"]
    oob = sorted({f"{x},{y}" for x, y in rule_fp["coords"] if (w > 0 and h > 0 and (x < 0 or y < 0 or x >= w or y >= h))})
    compatible = (not ts_mismatch) and (len(oob) == 0)
    return {
        "has_ts_cmp": has_ts_cmp,
        "ts_matches": ts_matches,
        "ts_total": len(rule_ts),
        "ts_mismatch": ts_mismatch,
        "oob_count": len(oob),
        "oob_sample": oob[:4],
        "compatible": compatible,
    }


def summarize_json(data: Any, path: Path) -> Tuple[str, str]:
    if not isinstance(data, dict):
        return "other", f"JSON {type(data).__name__}"

    if path.name.lower() == "floors.manifest.json" or (isinstance(data.get("floors"), list) and "layers" not in data):
        count = len(data.get("floors", []))
        return "manifest", f"manifest ({count} floor entries)"

    if isinstance(data.get("layers"), list):
        fp = extract_map_fingerprint(data)
        ts_count = len(data.get("tilesets", [])) if isinstance(data.get("tilesets"), (list, dict)) else 0
        kind_tag = "architectural" if ("tileGrid" in data or "coordinateSystem" in data) else "tilelab"
        return "map", f"{kind_tag} map {fp['width']}x{fp['height']}, {len(data['layers'])} layer(s), {ts_count} tileset(s)"

    if isinstance(data.get("tileGrid"), dict) or isinstance(data.get("coordinateSystem"), dict):
        fp = extract_map_fingerprint(data)
        return "map", f"architectural map {fp['width']}x{fp['height']}"

    grid_arr = data.get("grid") or data.get("tiles") or data.get("data")
    if isinstance(grid_arr, list) and grid_arr and isinstance(grid_arr[0], list):
        h = len(grid_arr)
        w = max((len(r) for r in grid_arr if isinstance(r, list)), default=0)
        return "map", f"grid map {w}x{h}"

    r_obj = data.get("rules") if isinstance(data.get("rules"), dict) else data
    if isinstance(r_obj, dict) and (any(k in r_obj for k in RULE_KEYS) or re.search(r"\.rules\.json$|_rules|-rules", path.name, re.IGNORECASE)):
        tc = len(r_obj.get("tileCategories", {})) if isinstance(r_obj.get("tileCategories"), dict) else 0
        npcs = len(r_obj.get("npcDialogues", {})) if isinstance(r_obj.get("npcDialogues"), dict) else 0
        items = len(r_obj.get("collectibles", {})) if isinstance(r_obj.get("collectibles"), dict) else 0
        puzzles = len(r_obj.get("barrelPuzzles", [])) if isinstance(r_obj.get("barrelPuzzles"), list) else (1 if isinstance(r_obj.get("barrelPuzzle"), dict) else 0)
        return "rules", f"rules ({tc} tile, {npcs} npc, {items} item, {puzzles} puzzle)"

    return "other", f"JSON object ({len(data)} key(s))"


def inspect_rules_issues(_path: Path, data: Dict[str, Any]) -> List[str]:
    issues: List[str] = []
    r_obj = data.get("rules") if isinstance(data.get("rules"), dict) else data
    if not isinstance(r_obj, dict):
        return ["`rules` field is not an object."]

    stray = sorted(EMBEDDED_MAP_KEYS.intersection(r_obj.keys()))
    if stray:
        issues.append(f"Contains embedded map key(s) inside rules: {', '.join(stray)}.")

    if "barrelPuzzle" in r_obj and "barrelPuzzles" not in r_obj:
        issues.append("Uses legacy singular `barrelPuzzle`; re-export inside game to migrate to `barrelPuzzles`.")

    tc = r_obj.get("tileCategories") if isinstance(r_obj.get("tileCategories"), dict) else {}
    co = r_obj.get("coordOverrides") if isinstance(r_obj.get("coordOverrides"), dict) else {}
    has_stair = any(str(v).strip().lower() in {"staircase", "stairs", "stair", "exit", "portal"} for v in list(tc.values()) + list(co.values()))
    if not has_stair:
        issues.append("No staircase tile rule assigned yet.")

    return issues


# -----------------------------------------------------------------------------
# Image Inspection & External Asset Indexing
# -----------------------------------------------------------------------------
def read_image_dimensions_from_bytes(raw: bytes) -> Optional[Tuple[int, int]]:
    n = len(raw)
    # PNG
    if n >= 24 and raw[:8] == b"\x89PNG\r\n\x1a\n" and raw[12:16] == b"IHDR":
        w, h = struct.unpack(">II", raw[16:24])
        return (w, h) if w > 0 and h > 0 else None
    # GIF
    if n >= 10 and (raw[:6] in (b"GIF87a", b"GIF89a")):
        w, h = struct.unpack("<HH", raw[6:10])
        return (w, h) if w > 0 and h > 0 else None
    # BMP
    if n >= 26 and raw[:2] == b"BM":
        w, h = struct.unpack("<ii", raw[18:26])
        return (abs(w), abs(h)) if w != 0 and h != 0 else None
    # WebP
    if n >= 30 and raw[:4] == b"RIFF" and raw[8:12] == b"WEBP":
        chunk = raw[12:16]
        if chunk == b"VP8X" and n >= 30:
            w = 1 + int.from_bytes(raw[24:27], "little")
            h = 1 + int.from_bytes(raw[27:30], "little")
            return (w, h)
        if chunk == b"VP8 " and n >= 30:
            w, h = struct.unpack("<HH", raw[26:30])
            return (w & 0x3FFF, h & 0x3FFF)
        if chunk == b"VP8L" and n >= 25 and raw[20] == 0x2F:
            b0, b1, b2, b3 = raw[21:25]
            w = 1 + (((b1 & 0x3F) << 8) | b0)
            h = 1 + (((b3 & 0x0F) << 10) | (b2 << 2) | ((b1 & 0xC0) >> 6))
            return (w, h)
    # JPEG
    if n >= 4 and raw[:2] == b"\xff\xd8":
        i = 2
        while i + 3 < n:
            if raw[i] != 0xFF:
                i += 1
                continue
            while i < n and raw[i] == 0xFF:
                i += 1
            if i >= n:
                break
            marker = raw[i]
            i += 1
            if marker in (0xD8, 0xD9) or (0xD0 <= marker <= 0xD7):
                continue
            if i + 2 > n:
                break
            seg_len = struct.unpack(">H", raw[i : i + 2])[0]
            if seg_len < 2 or i + seg_len > n:
                break
            if marker in (0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7, 0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF):
                if seg_len >= 7:
                    h, w = struct.unpack(">HH", raw[i + 3 : i + 7])
                    return (w, h) if w > 0 and h > 0 else None
            i += seg_len
    return None


def read_image_dimensions(path: Path) -> Optional[Tuple[int, int]]:
    try:
        return read_image_dimensions_from_bytes(path.read_bytes())
    except OSError:
        return None


def index_external_assets(assets_dir: Path) -> Optional[Dict[str, Any]]:
    if not assets_dir.is_dir():
        print(f"[WARN] Assets directory does not exist: {assets_dir}")
        return None
    by_sha256: Dict[str, Path] = {}
    by_filename: Dict[str, Path] = {}
    by_key: Dict[str, List[Path]] = {}
    count = 0
    for p in sorted(assets_dir.rglob("*")):
        if not p.is_file() or p.suffix.lower() not in IMAGE_EXTENSIONS:
            continue
        try:
            raw = p.read_bytes()
        except OSError:
            continue
        if not raw:
            continue
        count += 1
        by_sha256.setdefault(sha256_bytes(raw), p)
        by_filename.setdefault(p.name.lower(), p)
        key = normalize_match_key(p.name)
        if key:
            by_key.setdefault(key, []).append(p)
    print(f"[INFO] Indexed {count} external tileset image(s) in `{assets_dir}`.")
    return {"by_sha256": by_sha256, "by_filename": by_filename, "by_key": by_key}


def match_existing_asset(
    ts_name: str,
    raw_image_ref: Optional[str],
    img_bytes: Optional[bytes],
    asset_index: Optional[Dict[str, Any]],
) -> Optional[Tuple[Path, str]]:
    if not asset_index:
        return None

    if img_bytes:
        digest = sha256_bytes(img_bytes)
        exact_bytes_path = asset_index["by_sha256"].get(digest)
        if exact_bytes_path is not None:
            return exact_bytes_path, "sha256-exact"

    if isinstance(raw_image_ref, str) and raw_image_ref.strip() and not raw_image_ref.strip().lower().startswith("data:"):
        base_name = raw_image_ref.strip().replace("\\", "/").split("/")[-1]
        exact_name_path = asset_index["by_filename"].get(base_name.lower())
        if exact_name_path is not None:
            return exact_name_path, "filename-exact"

        norm_ref = normalize_match_key(base_name)
        ref_matches = asset_index["by_key"].get(norm_ref, []) if norm_ref else []
        if len(ref_matches) == 1:
            return ref_matches[0], "filename-normalized"

    norm_ts_name = normalize_match_key(ts_name)
    if norm_ts_name:
        name_matches = asset_index["by_key"].get(norm_ts_name, [])
        if len(name_matches) == 1:
            return name_matches[0], "name-match"

    return None


def detect_extension_from_bytes(raw: bytes) -> str:
    if raw.startswith(b"\x89PNG\r\n\x1a\n"):
        return ".png"
    if raw.startswith(b"\xff\xd8\xff"):
        return ".jpg"
    if raw.startswith(b"GIF87a") or raw.startswith(b"GIF89a"):
        return ".gif"
    if len(raw) >= 12 and raw[:4] == b"RIFF" and raw[8:12] == b"WEBP":
        return ".webp"
    if raw.startswith(b"BM"):
        return ".bmp"
    head_text = raw[:256].lstrip().lower()
    if head_text.startswith(b"<svg") or (head_text.startswith(b"<?xml") and b"<svg" in head_text):
        return ".svg"
    return ".png"


def has_known_image_signature(raw: bytes, ext: str) -> bool:
    if ext == ".png":
        return raw.startswith(b"\x89PNG\r\n\x1a\n")
    if ext == ".jpg":
        return raw.startswith(b"\xff\xd8\xff")
    if ext == ".gif":
        return raw.startswith(b"GIF87a") or raw.startswith(b"GIF89a")
    if ext == ".webp":
        return len(raw) >= 12 and raw[:4] == b"RIFF" and raw[8:12] == b"WEBP"
    if ext == ".bmp":
        return raw.startswith(b"BM")
    if ext == ".svg":
        head = raw[:512].lstrip().lower()
        return head.startswith(b"<svg") or b"<svg" in head
    return len(raw) > 0


def decode_base64_image(image_data: str) -> Tuple[bytes, str, bool]:
    if not isinstance(image_data, str) or not image_data.strip():
        raise ValueError("imageData is empty or not a string")

    trimmed = image_data.strip()
    mime_ext: Optional[str] = None
    payload = trimmed

    match = DATA_URI_RE.match(trimmed)
    if match:
        mime = match.group("mime").lower()
        mime_ext = MIME_TO_EXT.get(mime)
        payload = match.group("payload")
    elif trimmed.lower().startswith("data:"):
        raise ValueError("Unsupported or malformed data URI (expected Base64 image)")

    compact_payload = re.sub(r"\s+", "", payload)
    if not compact_payload:
        raise ValueError("Base64 image payload is empty")

    try:
        raw_bytes = base64.b64decode(compact_payload, validate=True)
    except (binascii.Error, ValueError) as exc:
        raise ValueError(f"Invalid or truncated Base64 data: {exc}") from exc

    if not raw_bytes:
        raise ValueError("Decoded image byte stream is 0 bytes")

    detected_ext = detect_extension_from_bytes(raw_bytes)
    ext = mime_ext or detected_ext
    sig_ok = has_known_image_signature(raw_bytes, ext)
    return raw_bytes, ext, sig_ok


# -----------------------------------------------------------------------------
# Base64 Tileset Extraction & Relinking
# -----------------------------------------------------------------------------
def extract_tilesets_for_file(
    json_path: Path,
    tilesets_dir: Path,
    compact: bool = False,
    force_backup: bool = False,
    asset_index: Optional[Dict[str, Any]] = None,
) -> int:
    print(f"\n=== Processing: {json_path} ===")
    data, err = load_and_validate_json(json_path)
    if err:
        print(f"[FAIL] {err}")
        return 1
    if not isinstance(data, dict):
        print("[FAIL] Top-level JSON must be an object.")
        return 1

    raw_ts_container = data.get("tilesets")
    if not isinstance(raw_ts_container, (list, dict)) or len(raw_ts_container) == 0:
        print("[OK]   No tilesets array/dict to extract.")
        return 0

    original_fingerprint = compute_layout_fingerprint(data)
    updated_data = copy.deepcopy(data)
    updated_tilesets = updated_data["tilesets"]

    tilesets_dir.mkdir(parents=True, exist_ok=True)
    used_filenames = set()
    extracted_count = 0
    relinked_count = 0
    external_ok_count = 0
    asset_usage: Dict[str, List[Any]] = {}
    failures: List[str] = []
    warnings: List[str] = []

    map_stem = sanitize_filename_part(json_path.stem, "map")

    ts_items: List[Tuple[Any, Any]] = (
        list(enumerate(updated_tilesets))
        if isinstance(updated_tilesets, list)
        else list(updated_tilesets.items())
    )

    for idx_key, ts in ts_items:
        if not isinstance(ts, dict):
            failures.append(f"Tileset entry `{idx_key}` is not an object")
            continue

        ts_id = ts.get("id", (idx_key + 1) if isinstance(idx_key, int) else idx_key)
        ts_name = str(ts.get("name") or f"tileset_{ts_id}")
        raw_image_data = ts.get("imageData")
        raw_image_ref = ts.get("image")
        tw = ts.get("tileWidth") or ts.get("tilewidth")

        def warn_columns_if_missing(dims: Optional[Tuple[int, int]]) -> None:
            if ts.get("columns"):
                return
            hint = ""
            if dims and isinstance(tw, int) and tw > 0 and dims[0] % tw == 0:
                hint = f" (looks like `columns={dims[0] // tw}` from {dims[0]}px width / {tw}px tileWidth)"
            warnings.append(
                f"Tileset {ts_id} ({ts_name}) has no explicit `columns` field{hint}; "
                "preserved as-is to keep map layout fingerprint unchanged."
            )

        if isinstance(raw_image_data, str) and raw_image_data.strip():
            try:
                img_bytes, ext, sig_ok = decode_base64_image(raw_image_data)
            except ValueError as exc:
                failures.append(f"Tileset {ts_id} ({ts_name}): {exc}")
                continue

            if not sig_ok:
                warnings.append(
                    f"Tileset {ts_id} ({ts_name}): decoded {len(img_bytes):,} bytes "
                    f"with unrecognized header for `{ext}` (still saved verbatim)."
                )

            embedded_dims = read_image_dimensions_from_bytes(img_bytes)
            matched = match_existing_asset(ts_name, raw_image_ref, img_bytes, asset_index)
            if matched is not None:
                matched_path, reason = matched
                disk_dims = read_image_dimensions(matched_path)
                dims_conflict = bool(embedded_dims and disk_dims and embedded_dims != disk_dims)
                if dims_conflict:
                    warnings.append(
                        f"Tileset {ts_id} ({ts_name}) matched `{matched_path.name}` by {reason}, "
                        f"but dimensions differ (embedded={embedded_dims[0]}x{embedded_dims[1]} vs "
                        f"disk={disk_dims[0]}x{disk_dims[1]}). Extracting embedded copy instead to preserve coordinates."
                    )
                else:
                    rel_ref = make_relative_posix_ref(json_path.parent, matched_path)
                    ts.pop("imageData", None)
                    ts["image"] = rel_ref
                    relinked_count += 1
                    asset_usage.setdefault(rel_ref, []).append(ts_id)
                    warn_columns_if_missing(disk_dims or embedded_dims)
                    note = "" if reason == "sha256-exact" else " [bytes differ — verify visually]"
                    print(f"[LINK] Tileset {str(ts_id):>3} ({ts_name}) -> {rel_ref} ({reason}){note}")
                    continue

            safe_name = sanitize_filename_part(ts_name, f"ts_{ts_id}")
            base_name = f"{map_stem}_ts{ts_id}_{safe_name}"
            file_name = f"{base_name}{ext}"
            suffix = 2
            while file_name.lower() in used_filenames:
                file_name = f"{base_name}_{suffix}{ext}"
                suffix += 1
            used_filenames.add(file_name.lower())

            out_img_path = tilesets_dir / file_name
            try:
                out_img_path.write_bytes(img_bytes)
            except OSError as exc:
                failures.append(f"Tileset {ts_id} ({ts_name}): failed to write {out_img_path}: {exc}")
                continue

            rel_ref = make_relative_posix_ref(json_path.parent, out_img_path)
            ts.pop("imageData", None)
            ts["image"] = rel_ref
            extracted_count += 1
            asset_usage.setdefault(rel_ref, []).append(ts_id)
            warn_columns_if_missing(embedded_dims)
            print(f"[IMG]  Tileset {str(ts_id):>3} ({ts_name}) -> {rel_ref} ({len(img_bytes):,} bytes)")
        elif isinstance(raw_image_ref, str) and raw_image_ref.strip():
            ref = raw_image_ref.strip()
            normalized_ref = ref.replace("\\", "/")
            if ref.lower().startswith("data:"):
                warnings.append(f"Tileset {ts_id} ({ts_name}) stores a data URI in `image` (left unchanged).")
            elif re.match(r"^https?://", ref, re.IGNORECASE):
                external_ok_count += 1
                print(f"[EXT]  Tileset {str(ts_id):>3} ({ts_name}) -> remote URL {ref}")
            else:
                resolved = (json_path.parent / normalized_ref).resolve()
                if resolved.exists() and resolved.stat().st_size > 0:
                    external_ok_count += 1
                    ts["image"] = normalized_ref
                    ts.pop("imageData", None)
                    asset_usage.setdefault(normalized_ref, []).append(ts_id)
                    warn_columns_if_missing(read_image_dimensions(resolved))
                else:
                    matched = match_existing_asset(ts_name, ref, None, asset_index)
                    if matched is not None:
                        matched_path, reason = matched
                        rel_ref = make_relative_posix_ref(json_path.parent, matched_path)
                        ts["image"] = rel_ref
                        ts.pop("imageData", None)
                        relinked_count += 1
                        asset_usage.setdefault(rel_ref, []).append(ts_id)
                        warn_columns_if_missing(read_image_dimensions(matched_path))
                        print(f"[LINK] Tileset {str(ts_id):>3} ({ts_name}) -> {rel_ref} ({reason}, repaired missing ref)")
                    else:
                        failures.append(f"Tileset {ts_id} ({ts_name}): missing or 0-byte image `{ref}`")
        else:
            matched = match_existing_asset(ts_name, None, None, asset_index)
            if matched is not None:
                matched_path, reason = matched
                rel_ref = make_relative_posix_ref(json_path.parent, matched_path)
                ts["image"] = rel_ref
                ts.pop("imageData", None)
                relinked_count += 1
                asset_usage.setdefault(rel_ref, []).append(ts_id)
                warn_columns_if_missing(read_image_dimensions(matched_path))
                print(f"[LINK] Tileset {str(ts_id):>3} ({ts_name}) -> {rel_ref} ({reason}, restored from stripped entry)")
            else:
                warnings.append(f"Tileset {ts_id} ({ts_name}) has neither `imageData` nor `image`.")

    shared_assets = {ref: ids for ref, ids in asset_usage.items() if len(ids) > 1}
    if shared_assets:
        print("[INFO] Multiple tileset entries reference the same image file:")
        for ref, ids in sorted(shared_assets.items()):
            print(f"       - {ref} <- tileset ID(s): {ids}")

    for w in warnings:
        print(f"[WARN] {w}")

    if failures:
        print("[FAIL] Extraction aborted because of the following errors:")
        for msg in failures:
            print(f"       - {msg}")
        print("       Original JSON was NOT overwritten (any newly written images remain in folder).")
        return 1

    updated_fingerprint = compute_layout_fingerprint(updated_data)
    if updated_fingerprint != original_fingerprint:
        print("[FAIL] Integrity check failed: non-image map data fingerprint changed! Aborting write.")
        return 1

    if extracted_count == 0 and relinked_count == 0:
        print(f"[OK]   No embedded Base64 images needed extraction/relinking ({external_ok_count} external ref(s) verified).")
        return 0

    backup_path = json_path.with_suffix(json_path.suffix + ".bak")
    if not backup_path.exists() or force_backup:
        shutil.copy2(json_path, backup_path)
        print(f"[BAK]  Saved backup: {backup_path}")

    tmp_path = json_path.with_suffix(json_path.suffix + ".tmp")
    try:
        serialized = (
            json.dumps(updated_data, separators=(",", ":"), ensure_ascii=False)
            if compact
            else json.dumps(updated_data, indent=2, ensure_ascii=False)
        )
        tmp_path.write_text(serialized + "\n", encoding="utf-8")

        recheck_data, recheck_err = load_and_validate_json(tmp_path)
        if recheck_err:
            raise ValueError(f"Temp JSON re-validation failed: {recheck_err}")
        if compute_layout_fingerprint(recheck_data) != original_fingerprint:
            raise ValueError("Temp JSON layout fingerprint mismatch")

        os.replace(tmp_path, json_path)
    except Exception as exc:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        print(f"[FAIL] Safe write failed: {exc}")
        return 1

    print(
        f"[DONE] Relinked {relinked_count} tileset(s), extracted {extracted_count} image(s) to `{tilesets_dir}`, "
        f"verified {external_ok_count} external ref(s), updated `{json_path}` ({json_path.stat().st_size:,} bytes), "
        f"SHA-256 layout unchanged ({updated_fingerprint[:12]}...)."
    )
    return 0


# -----------------------------------------------------------------------------
# Directory Discovery, Manifest Generation & Audit
# -----------------------------------------------------------------------------
def find_subfolder_jsons(directory: Path) -> List[Path]:
    found: List[Path] = []
    for p in sorted(directory.rglob("*.json")):
        if not p.is_file() or p.parent.resolve() == directory.resolve():
            continue
        if p.name.endswith((".bak", ".tmp")):
            continue
        rel_parts = p.relative_to(directory).parts
        if any(part.lower() in IGNORED_SUBDIRS for part in rel_parts[:-1]):
            continue
        found.append(p)
    return found


def write_floors_manifest(directory: Path, manifest_path: Path, recursive: bool = False) -> int:
    pattern = "**/*.json" if recursive else "*.json"
    json_files = sorted(
        p for p in directory.glob(pattern)
        if p.is_file()
        and not p.name.endswith((".bak", ".tmp"))
        and p.resolve() != manifest_path.resolve()
        and (not recursive or not any(part.lower() in IGNORED_SUBDIRS for part in p.relative_to(directory).parts[:-1]))
    )

    existing_by_file: Dict[str, Dict[str, Any]] = {}
    if manifest_path.exists():
        old_data, old_err = load_and_validate_json(manifest_path)
        if not old_err and isinstance(old_data, dict) and isinstance(old_data.get("floors"), list):
            for entry in old_data["floors"]:
                if isinstance(entry, dict) and entry.get("fileName"):
                    existing_by_file[str(entry["fileName"]).lower()] = entry

    maps: List[Tuple[Path, Dict[str, Any]]] = []
    rules: List[Tuple[Path, Dict[str, Any]]] = []

    for jf in json_files:
        data, err = load_and_validate_json(jf)
        if err or not isinstance(data, dict):
            continue
        kind, _ = summarize_json(data, jf)
        if kind == "map":
            maps.append((jf, data))
        elif kind == "rules":
            rules.append((jf, data))

    if not maps:
        print("[WARN] No valid map JSON files found — skipping manifest write.")
        return 1

    used_ids = set()
    entries: List[Dict[str, Any]] = []
    next_fallback = 1

    for mf, mdata in maps:
        rel_map = make_relative_posix_ref(directory, mf)
        prev = existing_by_file.get(rel_map.lower()) or existing_by_file.get(mf.name.lower()) or {}
        inferred_id, inferred_num, inferred_label = infer_floor_info(mf.name, next_fallback)

        floor_id = str(prev.get("id") or inferred_id)
        if floor_id in used_ids:
            suffix = 2
            while f"{floor_id}-{suffix}" in used_ids:
                suffix += 1
            floor_id = f"{floor_id}-{suffix}"
        used_ids.add(floor_id)

        prev_num = safe_int(prev.get("floorNumber"))
        floor_num = prev_num if prev_num is not None else inferred_num
        floor_label = str(prev.get("label") or inferred_label)
        if floor_num >= next_fallback:
            next_fallback = floor_num + 1

        entries.append({
            "id": floor_id,
            "floorNumber": floor_num,
            "label": floor_label,
            "fileName": rel_map,
            "_map_fp": extract_map_fingerprint(mdata),
            "_map_stem": strip_map_extension(mf.name).lower(),
            "_norm_map_stem": normalize_floor_match_stem(mf.name),
            "_norm_floor_id": normalize_floor_match_stem(floor_id),
            "_prev_rules": str(prev.get("rulesFile") or ""),
        })

    map_num_counts: Dict[int, int] = {}
    for e in entries:
        map_num_counts[e["floorNumber"]] = map_num_counts.get(e["floorNumber"], 0) + 1

    rule_num_counts: Dict[int, int] = {}
    rules_by_rel: Dict[str, Dict[str, Any]] = {}
    for rf, rdata in rules:
        rules_by_rel[make_relative_posix_ref(directory, rf).lower()] = rdata
        rn = safe_int(rdata.get("floorNumber"))
        if rn is not None:
            rule_num_counts[rn] = rule_num_counts.get(rn, 0) + 1

    candidate_pairs: List[Tuple[int, int, int, str, Dict[str, Any]]] = []
    for m_idx, e in enumerate(entries):
        floor_id_l = e["id"].lower()
        floor_num = e["floorNumber"]
        rel_map_l = e["fileName"].lower()
        map_name_l = rel_map_l.split("/")[-1]
        map_fp = e["_map_fp"]

        for r_idx, (rf, rdata) in enumerate(rules):
            rel_rule = make_relative_posix_ref(directory, rf)
            r_stem = strip_map_extension(rf.name).lower()
            norm_r_stem = normalize_floor_match_stem(rf.name)
            r_floor_id = str(rdata.get("floorId") or "").lower()
            r_file = str(rdata.get("fileName") or "").lower()
            r_num = safe_int(rdata.get("floorNumber"))
            _, r_inferred_num, _ = infer_floor_info(rf.name, -9999)
            rule_fp = extract_rules_fingerprint(rdata)
            fit = evaluate_map_rule_fit(map_fp, rule_fp)

            score = 0
            exact_id_or_file = False
            if r_floor_id and r_floor_id == floor_id_l:
                score += 100
                exact_id_or_file = True
            elif r_file and r_file in {map_name_l, rel_map_l}:
                score += 95
                exact_id_or_file = True
            elif r_stem in {floor_id_l, e["_map_stem"]}:
                score += 75
            elif norm_r_stem and norm_r_stem in {e["_norm_map_stem"], e["_norm_floor_id"]}:
                score += 65

            if fit["has_ts_cmp"]:
                if fit["ts_matches"] > 0:
                    ratio = fit["ts_matches"] / max(1, fit["ts_total"])
                    score += int(round(50 + ratio * 80))
                    if fit["ts_matches"] == fit["ts_total"]:
                        score += 20
                else:
                    score -= 150

            if fit["oob_count"] > 0:
                score -= min(120, fit["oob_count"] * 25)
            elif rule_fp["coords"]:
                score += 15

            if r_inferred_num != -9999 and r_inferred_num == floor_num and map_num_counts.get(floor_num) == 1:
                score += 35
            if r_num is not None and r_num == floor_num and map_num_counts.get(floor_num) == 1 and rule_num_counts.get(r_num) == 1:
                score += 25

            if score >= 25 and (not fit["ts_mismatch"] or exact_id_or_file):
                candidate_pairs.append((score, m_idx, r_idx, rel_rule, fit))

    candidate_pairs.sort(key=lambda item: (-item[0], item[1], item[2]))
    claimed_maps = set()
    claimed_rules = set()
    fit_notes: Dict[int, str] = {}
    for _score, m_idx, r_idx, rel_rule, fit in candidate_pairs:
        if m_idx in claimed_maps or r_idx in claimed_rules:
            continue
        entries[m_idx]["rulesFile"] = rel_rule
        claimed_maps.add(m_idx)
        claimed_rules.add(r_idx)
        if fit["has_ts_cmp"]:
            fit_notes[m_idx] = f"ts {fit['ts_matches']}/{fit['ts_total']}" + (f", OOB={fit['oob_count']}" if fit["oob_count"] else "")
        elif fit["oob_count"]:
            fit_notes[m_idx] = f"OOB={fit['oob_count']}"

    for idx, e in enumerate(entries):
        prev_r = e.pop("_prev_rules", "")
        map_fp = e.pop("_map_fp", {"used_ts": [], "declared_ts": [], "width": 0, "height": 0})
        e.pop("_map_stem", None)
        e.pop("_norm_map_stem", None)
        e.pop("_norm_floor_id", None)
        if "rulesFile" not in e and prev_r:
            prev_rdata = rules_by_rel.get(prev_r.lower())
            if prev_rdata is not None:
                prev_fit = evaluate_map_rule_fit(map_fp, extract_rules_fingerprint(prev_rdata))
                if prev_fit["compatible"]:
                    e["rulesFile"] = prev_r
                else:
                    print(
                        f"[WARN] Dropped incompatible previous pairing: {e['fileName']} <-> {prev_r} "
                        f"(ts {prev_fit['ts_matches']}/{prev_fit['ts_total']}, OOB={prev_fit['oob_count']})."
                    )
            else:
                e["rulesFile"] = prev_r
        e["_note"] = fit_notes.get(idx, "")
        e["_map_ts"] = map_fp["used_ts"] or map_fp["declared_ts"]

    unmatched_rules = [make_relative_posix_ref(directory, rf) for r_idx, (rf, _) in enumerate(rules) if r_idx not in claimed_rules]

    print_notes = {e["fileName"]: (e.pop("_note", ""), e.pop("_map_ts", [])) for e in entries}
    entries.sort(key=lambda e: (e["floorNumber"], e["label"].lower()))
    manifest_payload = {"version": 1, "floors": entries}
    manifest_path.write_text(json.dumps(manifest_payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    with_rules = sum(1 for e in entries if e.get("rulesFile"))
    print(f"\n[MANIFEST] Wrote {manifest_path.name} with {len(entries)} floor(s) ({with_rules} paired with rules JSON).")
    for e in entries:
        note, m_ts = print_notes.get(e["fileName"], ("", []))
        ts_str = f"ts={m_ts}" if m_ts else "ts=[]"
        rnote = f" + {e['rulesFile']}" + (f" [{note}]" if note else "") if e.get("rulesFile") else " (no rules file yet)"
        print(f"  - FL {e['floorNumber']:>2} | {e['label']:<16} | {e['fileName']} ({ts_str}){rnote}")
    if unmatched_rules:
        print(f"[WARN] Unmatched rules file(s) not paired to any map: {', '.join(unmatched_rules)}")
    return 0


def audit_directory(
    directory: Path,
    expected_count: int,
    recursive: bool = False,
    asset_index: Optional[Dict[str, Any]] = None,
) -> int:
    print(f"\n=== Directory Audit: {directory.resolve()} ===")
    if not directory.is_dir():
        print(f"[FAIL] Directory does not exist: {directory}")
        return 1

    pattern = "**/*.json" if recursive else "*.json"
    json_files = sorted(
        p for p in directory.glob(pattern)
        if p.is_file()
        and not p.name.endswith((".bak", ".tmp"))
        and (not recursive or not any(part.lower() in IGNORED_SUBDIRS for part in p.relative_to(directory).parts[:-1]))
    )

    valid_count = 0
    map_count = 0
    rules_count = 0
    manifest_count = 0
    empty_files: List[Path] = []
    invalid_files: List[Tuple[Path, str]] = []
    missing_refs: List[str] = []
    rules_warnings: List[Tuple[str, List[str]]] = []
    rules_floor_nums: Dict[int, List[str]] = {}

    for jf in json_files:
        size = jf.stat().st_size
        data, err = load_and_validate_json(jf)
        if err:
            if "EMPTY FILE" in err or "WHITESPACE ONLY" in err:
                empty_files.append(jf)
                print(f"  [EMPTY]   {jf.name:<38} ({size:>10,} bytes) — {err}")
            else:
                invalid_files.append((jf, err))
                print(f"  [INVALID] {jf.name:<38} ({size:>10,} bytes) — {err}")
            continue

        valid_count += 1
        kind, summary = summarize_json(data, jf)
        if kind == "map":
            map_count += 1
        elif kind == "rules":
            rules_count += 1
            if isinstance(data, dict):
                r_issues = inspect_rules_issues(jf, data)
                if r_issues:
                    rules_warnings.append((jf.name, r_issues))
                rn = safe_int(data.get("floorNumber"))
                if rn is not None:
                    rules_floor_nums.setdefault(rn, []).append(jf.name)
        elif kind == "manifest":
            manifest_count += 1

        embedded_b64 = 0
        ext_ok = 0
        ext_bad = 0
        if kind == "map" and isinstance(data, dict) and isinstance(data.get("tilesets"), (list, dict)):
            ts_iter = data["tilesets"] if isinstance(data["tilesets"], list) else list(data["tilesets"].values())
            for ts in ts_iter:
                if not isinstance(ts, dict):
                    continue
                if isinstance(ts.get("imageData"), str) and ts["imageData"].strip():
                    embedded_b64 += 1
                elif isinstance(ts.get("image"), str) and ts["image"].strip():
                    ref = ts["image"].strip()
                    if ref.lower().startswith("data:") or re.match(r"^https?://", ref, re.IGNORECASE):
                        ext_ok += 1
                    else:
                        target = (jf.parent / ref.replace("\\", "/")).resolve()
                        if target.exists() and target.stat().st_size > 0:
                            ext_ok += 1
                        else:
                            ext_bad += 1
                            matched = match_existing_asset(str(ts.get("name") or ""), ref, None, asset_index)
                            hint = f" [match found in assets-dir: {matched[0].name}]" if matched else ""
                            missing_refs.append(f"{jf.name} -> {ref}{hint}")

        extra = ""
        if kind == "map" and isinstance(data, dict):
            mfp = extract_map_fingerprint(data)
            ts_list = mfp["used_ts"] or mfp["declared_ts"]
            if ts_list:
                extra += f" | ts=[{','.join(ts_list)}]"
        elif kind == "rules" and isinstance(data, dict):
            rfp = extract_rules_fingerprint(data)
            if rfp["ts_ids"]:
                extra += f" | rule_ts=[{','.join(rfp['ts_ids'])}]"
            if rfp["max_x"] >= 0:
                extra += f" | max_xy=({rfp['max_x']},{rfp['max_y']})"
        if embedded_b64 or ext_ok or ext_bad:
            extra += f" | b64={embedded_b64}, ext_ok={ext_ok}, ext_missing={ext_bad}"
        rel_display = make_relative_posix_ref(directory, jf)
        print(f"  [VALID]   {rel_display:<38} ({size:>10,} bytes) — {summary}{extra}")

    subfolder_jsons = [] if recursive else find_subfolder_jsons(directory)

    non_manifest_found = len(json_files) - manifest_count
    print("\n--- Audit Summary ---")
    print(f"  Found JSON files : {non_manifest_found} (expected: {expected_count}, manifests: {manifest_count})")
    print(f"  Breakdown        : maps={map_count}, rules={rules_count}, manifests={manifest_count}")
    print(f"  Valid JSON files : {valid_count}")
    print(f"  Empty files      : {len(empty_files)}")
    print(f"  Invalid/Truncated: {len(invalid_files)}")
    print(f"  Missing img refs : {len(missing_refs)}")

    if subfolder_jsons:
        print(f"  [WARN] Found {len(subfolder_jsons)} JSON file(s) inside subfolders (skipped without --recursive):")
        for sp in subfolder_jsons[:10]:
            print(f"         - {make_relative_posix_ref(directory, sp)}")
        print("         Tip: Re-run with `--recursive --write-manifest` or move them into the main folder.")

    if non_manifest_found < expected_count:
        gap = expected_count - non_manifest_found
        print(f"  [WARN] {gap} expected file(s) are not present in this directory.")
    if rules_count == 0:
        print("  [INFO] No `.rules.json` files found on disk yet. Export rules inside the game drawer and re-run with `--write-manifest`.")
    if empty_files:
        print("  [WARN] Empty attachments need to be re-exported/re-uploaded:")
        for ef in empty_files:
            print(f"         - {ef}")
    if rules_warnings:
        print("  [WARN] Rules file checks:")
        for rname, issues in rules_warnings:
            for msg in issues:
                print(f"         - {rname}: {msg}")
    dup_nums = {n: names for n, names in rules_floor_nums.items() if len(names) > 1}
    if dup_nums:
        print("  [WARN] Duplicate floorNumber values across rules JSONs:")
        for n, names in sorted(dup_nums.items()):
            print(f"         - floorNumber={n}: {', '.join(names)}")
    if missing_refs:
        print("  [WARN] Missing or 0-byte tileset image references:")
        for mr in missing_refs:
            print(f"         - {mr}")

    has_issues = bool(empty_files or invalid_files or missing_refs or non_manifest_found < expected_count)
    return 1 if has_issues else 0


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Validate tilemap JSON files, pair rules JSONs, extract Base64 tilesets, and write floors.manifest.json."
    )
    parser.add_argument(
        "json_files",
        nargs="*",
        help="One or more map JSON files to validate and extract (e.g. groundfloormap.json).",
    )
    parser.add_argument(
        "--dir",
        default=".",
        help="Directory to audit for all JSON attachments (default: current directory).",
    )
    parser.add_argument(
        "--tilesets-dir",
        default="",
        help="Output directory for extracted tileset images (default: <json_dir>/assets/tilesets).",
    )
    parser.add_argument(
        "--assets-dir",
        default="",
        help="Folder containing existing external tileset PNGs to relink against and check pixel dimensions.",
    )
    parser.add_argument(
        "--expected",
        type=int,
        default=10,
        help="Expected total JSON attachment count excluding manifest (default: 10).",
    )
    parser.add_argument(
        "--recursive",
        action="store_true",
        help="Scan subdirectories during audit and manifest generation.",
    )
    parser.add_argument(
        "--audit-only",
        action="store_true",
        help="Only validate and audit files without extracting or rewriting map JSONs.",
    )
    parser.add_argument(
        "--write-manifest",
        action="store_true",
        help="Generate/update floors.manifest.json so the HTML game auto-loads all maps and rules files.",
    )
    parser.add_argument(
        "--manifest-path",
        default="",
        help="Custom output path for manifest JSON (default: <dir>/floors.manifest.json).",
    )
    parser.add_argument(
        "--compact",
        action="store_true",
        help="Write updated JSON without indentation to minimize file size.",
    )
    parser.add_argument(
        "--force-backup",
        action="store_true",
        help="Overwrite an existing `.bak` backup file before updating JSON.",
    )
    return parser.parse_args()


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (AttributeError, OSError, ValueError):
                pass

    args = parse_args()
    exit_code = 0

    asset_index: Optional[Dict[str, Any]] = None
    if args.assets_dir:
        asset_index = index_external_assets(Path(args.assets_dir))
        if asset_index is None:
            exit_code = 1

    if not args.audit_only and args.json_files:
        for file_arg in args.json_files:
            json_path = Path(file_arg)
            ts_dir = Path(args.tilesets_dir) if args.tilesets_dir else (json_path.parent / "assets" / "tilesets")
            rc = extract_tilesets_for_file(
                json_path=json_path,
                tilesets_dir=ts_dir,
                compact=args.compact,
                force_backup=args.force_backup,
                asset_index=asset_index,
            )
            if rc != 0:
                exit_code = 1

    base_dir = Path(args.dir)
    if args.write_manifest:
        m_path = Path(args.manifest_path) if args.manifest_path else (base_dir / "floors.manifest.json")
        if write_floors_manifest(base_dir, m_path, recursive=args.recursive) != 0:
            exit_code = 1

    audit_rc = audit_directory(
        base_dir,
        expected_count=args.expected,
        recursive=args.recursive,
        asset_index=asset_index,
    )
    if audit_rc != 0:
        exit_code = 1

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())