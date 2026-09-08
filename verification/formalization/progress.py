#!/usr/bin/env python3
"""Report route coverage only when the saved remote audit matches current sources.

The ledger maps written proof units to Lean results by manual mathematical
review. This script validates that bookkeeping; it does not prove the mapping.
"""
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent


def main():
    ledger = json.loads((OUT / "route-progress.json").read_text())
    route = json.loads((ROOT / ledger["route"]).read_text())
    checked = json.loads((OUT / "checked-state.json").read_text())
    proof_labels = {label for label in route["topological_order"] if not label.startswith("def:")}
    assert len(proof_labels) == route["proof_count"]
    complete = set(ledger["completed"])
    partial = set(ledger["partial"])
    assert complete <= proof_labels and partial <= proof_labels
    assert not complete & partial
    expected = {"Showcase.lean", "HotSpots.lean", "lakefile.toml"}
    expected.update(str(p.relative_to(ROOT)) for p in (ROOT / "HotSpots").rglob("*.lean"))
    assert expected == set(checked["source_sha256"]), "Source inventory changed; rerun check_foundations.py"
    for file, digest in checked["source_sha256"].items():
        assert hashlib.sha256((ROOT / file).read_bytes()).hexdigest() == digest, (
            f"{file} changed after the remote audit; rerun check_foundations.py")
    assert checked["definitions_unchanged"] and checked["main_type_unchanged"]
    assert all(check["exit_code"] == 0 for check in checked["checks"])
    for unit in ledger["completed"].values():
        assert all(file in expected for file in unit["files"])
    count, total = len(complete), len(proof_labels)
    print(f"{100 * count / total:.1f}%: {count}/{total} selected proof units covered.")
    print(f"Remote audit: {checked['checked_at_utc']} in {checked['server']}:{checked['directory']}")
    print("Manual semantic coverage; units differ in difficulty. The main theorem is still unfinished.")
    publication = json.loads((OUT / "publication.json").read_text())
    threshold = math.ceil(publication["last_published_completed"] +
                          publication["minimum_percentage_point_gain"] * total / 100)
    threshold = min(threshold, total)
    assert threshold == publication["next_completed_threshold"]
    if count >= threshold:
        print("GitHub checkpoint due: update README and publication.json, commit, and push HEAD:main.")
    else:
        print(f"Next GitHub checkpoint: {threshold}/{total} units ({100 * threshold / total:.1f}%).")


if __name__ == "__main__":
    main()
