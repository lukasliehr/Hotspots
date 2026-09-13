#!/usr/bin/env python3
"""Check the source distribution's SHA-256 manifest without downloading or compiling."""
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parent
checked = 0
for line in (root / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines():
    expected, name = line.split("  ", 1)
    path = (root / name).resolve()
    if not path.is_relative_to(root) or not path.is_file():
        raise SystemExit("Missing or invalid package path: " + name)
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit("File differs from the supplied package: " + name)
    checked += 1
print(f"Verified {checked} supplied files; all SHA-256 checks passed.")
