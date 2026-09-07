"""Verify the original extracted handoff using only Python's standard library."""

from hashlib import sha256
from pathlib import Path
import json


root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "HANDOFF_MANIFEST.json").read_text())
failures = []
for name, expected in manifest["file_hashes"].items():
    path = root / name
    if not path.is_file():
        failures.append(f"Missing: {name}")
    elif sha256(path.read_bytes()).hexdigest() != expected:
        failures.append(f"Changed: {name}")
if failures:
    raise SystemExit("\n".join(failures))
print(f"Verified {len(manifest['file_hashes'])} payload files.")
print("This checks delivery integrity, not mathematical or Lean correctness.")
