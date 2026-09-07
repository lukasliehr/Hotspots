#!/usr/bin/env python3
"""Check preservation of the target, then build and audit on lemma.farm only.

This certifies the implemented support slice, not completion of HotSpots.main.
"""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
ORIGINAL_COMMIT = "fcc72de"
ORIGINAL_HASH = "238726b71f807589ac8310e5e9a119fc2b8df742261b04635ec9bfcc7f7d9a17"


def main():
    original = subprocess.check_output(
        ["git", "show", ORIGINAL_COMMIT + ":Showcase.lean"], cwd=ROOT, text=True)
    assert hashlib.sha256(original.encode()).hexdigest() == ORIGINAL_HASH
    old_defs = original.split("abbrev Space", 1)[1].split("/-- Theorem 1.1", 1)[0].strip()
    new_defs = (ROOT / "HotSpots/Definitions.lean").read_text().split("abbrev Space", 1)[1]
    new_defs = new_defs.rsplit("end HotSpots", 1)[0].strip()
    assert new_defs == old_defs, "Original definitions changed"
    original_target = original.split("theorem main :", 1)[1].split(":= by", 1)[0]
    current_target = (ROOT / "Showcase.lean").read_text().split("theorem main :", 1)[1].split(":= by", 1)[0]
    assert current_target == original_target, "Original main theorem type changed"
    print("Original definitions and final theorem type are unchanged.", flush=True)
    records = []
    for label, args in [
        ("build", ["build", "HotSpots", "Showcase"]),
        ("foundations-axioms", ["lean", "verification/formalization/CheckFoundations.lean"]),
        ("main-and-statement-audit", ["lean", "verification/StatementAudit.lean"]),
    ]:
        command = [sys.executable, "verification/remote_check.py", *args]
        result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        (OUT / (label + ".log")).write_text(result.stdout)
        print(result.stdout, end="", flush=True)
        records.append({"label": label, "command": command, "exit_code": result.returncode})
        if result.returncode:
            raise SystemExit(result.returncode)
    source_files = [ROOT / "Showcase.lean", ROOT / "HotSpots.lean", ROOT / "lakefile.toml"]
    source_files += sorted((ROOT / "HotSpots").rglob("*.lean"))
    (OUT / "checked-state.json").write_text(json.dumps({
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "server": "lukas@lemma.farm", "directory": "/home/lukas/HotSpots",
        "original_commit": ORIGINAL_COMMIT,
        "definitions_unchanged": True, "main_type_unchanged": True,
        "scope": "Implemented support library; the main theorem is audited separately and may remain unfinished.",
        "checks": records,
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in source_files},
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
