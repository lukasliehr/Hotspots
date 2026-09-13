#!/usr/bin/env python3
"""Reproduce the remote verification using the existing pinned dependencies."""
from pathlib import Path
import datetime, hashlib, json, os, subprocess, sys, time
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification"))
from local_check import check_environment, check_pins, check_packages
os.environ["PATH"] = "/home/lukas/.elan/bin:" + os.environ.get("PATH", "")
os.environ["LEAN_NUM_THREADS"] = "4"
LOGS = ROOT / "verification/remote-logs"
LOGS.mkdir(exist_ok=True)
receipt = {"started_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "host": "lemma.farm", "directory": str(ROOT), "checks": [], "complete": False}
def save():
    (ROOT / "verification/remote-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
def run(label, args):
    print("START", label, " ".join(args), flush=True)
    start = time.monotonic()
    with (LOGS / (label + ".log")).open("w") as log:
        p = subprocess.run(args, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    receipt["checks"].append({"label": label, "command": args, "exit_code": p.returncode,
                              "elapsed_seconds": round(time.monotonic() - start, 2)})
    save()
    print("FINISH", label, p.returncode, flush=True)
    if p.returncode:
        print((LOGS / (label + ".log")).read_text()[-14000:], flush=True)
        raise SystemExit(p.returncode)
try:
    receipt["lean_version"] = check_environment()
    original = (ROOT / "verification/Showcase_Checked.original.lean.txt").read_text()
    checked = (ROOT / "Showcase_Checked.lean").read_text()
    defs = (ROOT / "HotSpots/Definitions.lean").read_text()
    def theorem_type(t):
        start = t.index("theorem main :")
        return t[start:t.index(" := by", start)]
    assert theorem_type(original) == theorem_type(checked)
    assert original[original.index("/-- Real Euclidean"):original.index("/-- Theorem 1.1")].strip() == defs[defs.index("/-- Real Euclidean"):defs.rindex("end HotSpots")].strip()
    receipt["main_type_unchanged"] = True
    receipt["definitions_unchanged"] = True
    receipt["dependencies"] = json.loads((ROOT / "verification/reused-dependencies.json").read_text())
    save()
    run("build", ["lake", "--no-cache", "build", "Showcase"])
    out = ROOT / ".lake/build/lib/lean/Showcase_Checked.olean"
    run("checked-compile", ["lake", "--no-cache", "env", "lean", "-DwarningAsError=true", "-o", str(out), "Showcase_Checked.lean"])
    run("checked-axioms", ["lake", "--no-cache", "env", "lean", "-DwarningAsError=true", "verification/CheckShowcase.lean"])
    run("original-statement-audit", ["lake", "--no-cache", "env", "lean", "verification/StatementAudit.lean"])
    check_pins()
    check_packages()
    receipt["source_sha256"] = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(ROOT.rglob("*.lean")) if ".lake" not in p.parts}
    receipt["checked_olean_sha256"] = hashlib.sha256(out.read_bytes()).hexdigest()
    receipt["finished_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    receipt["complete"] = True
    save()
    print("VERIFICATION COMPLETE", flush=True)
except BaseException as e:
    receipt["error"] = str(e)
    save()
    raise
