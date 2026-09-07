"""Check the exact local sources using the project's documented remote Lean setup.

No remote source files are written. The audit's `import Showcase` is replaced
in memory by the exact local Showcase.lean, so no existing Showcase.olean is
trusted. Run from any directory with Python 3 and the existing SSH access.
"""

from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import subprocess


ROOT = Path(__file__).resolve().parent.parent
VERIFY = ROOT / "verification"
SSH = ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "lukas@lemma.farm"]
REMOTE = "cd /home/lukas/HotSpots && "
EXPECTED_MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"


def run(command, stdin=None):
    return subprocess.run(
        SSH + [REMOTE + command], input=stdin, text=True,
        capture_output=True, timeout=180,
    )


source = (ROOT / "Showcase.lean").read_text()
audit = (VERIFY / "StatementAudit.lean").read_text()
assert audit.startswith("import Showcase\n")
combined = source + "\n" + audit.removeprefix("import Showcase\n")
environment = run(
    "/home/lukas/.elan/bin/lean --version && "
    "git -C .lake/packages/mathlib rev-parse HEAD && "
    "sha256sum Showcase.lean lake-manifest.json"
)
if environment.returncode:
    raise RuntimeError(environment.stdout + environment.stderr)
if "version 4.33.0," not in environment.stdout or EXPECTED_MATHLIB not in environment.stdout:
    raise RuntimeError("Remote toolchain or Mathlib changed: " + environment.stdout)

hashes = {
    str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
    for path in [ROOT / "Showcase.lean", ROOT / "convex_hot_spots_sqrt_e.tex",
                 ROOT / "lake-manifest.json", VERIFY / "StatementAudit.lean"]
}
for name in ["Showcase.lean", "lake-manifest.json"]:
    if hashes[name] + "  " + name not in environment.stdout:
        raise RuntimeError("Remote/local mismatch: " + name)

metadata = {
    "checked_at_utc": datetime.now(timezone.utc).isoformat(),
    "sha256": hashes,
    "environment": environment.stdout,
    "execution": "Exact local Showcase source, followed by audit source without its import; lean --stdin",
}
for name, content in [("fresh-compile", source), ("statement-audit", combined)]:
    result = run("/home/lukas/.elan/bin/lake env lean --stdin", content)
    log = result.stdout + result.stderr + "\nLean exit code: " + str(result.returncode) + "\n"
    (VERIFY / (name + ".log")).write_text(log)
    print(name + ": exit code " + str(result.returncode))
    metadata[name + "_exit_code"] = result.returncode
    if result.returncode:
        print(log)
        (VERIFY / "statement-audit-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
        raise SystemExit(result.returncode)

(VERIFY / "statement-audit-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
print("Audit completed. The original main theorem still depends on sorryAx.")
