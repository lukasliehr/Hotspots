# Final verification

**100.0% — 204/204 proof units verified.**

Final local audit: 2026-09-12T21:10:23.289120+00:00.

`verification/formalization/check_foundations.py --final` succeeded on the original project.
Showcase compiled without `sorry`. All 16,165 support declarations and `HotSpots.main`
use only `propext`, `Classical.choice`, and `Quot.sound`. The original definitions
and exact type of both conclusions were unchanged. The build used 10,418 jobs
and reused unchanged `.olean` files.

The original final receipt is `formalization/checked-state.json`. The original
Git-history-dependent audit runner is omitted; README.md gives the standalone
build and Lean axiom-check commands for this distribution.
