# Convex hot spots: completed mathematical preparation

**100% mathematical autoformalization preparation is complete.** The selected written route proves both conclusions of the unchanged `HotSpots.main` from the pinned primitives and explicit intermediate constructions. No new Lean code, scaffold or checker run was performed; the original Lean proof remains unfinished.

Start with [ACCOUNT_HANDOFF.md](ACCOUNT_HANDOFF.md), [READINESS_AUDIT.md](READINESS_AUDIT.md), and [READY_ROUTE.md](READY_ROUTE.md). The latter selects 204 proof units and one definition in dependency order. The complete supplement contains 225 statements and 217 proof contracts, including retained alternatives.

The final [analytic lower construction](MATHLIB_DETERMINISTIC_LOWER.md) replaces all needed stochastic arguments with actual heat comparisons. Together with the [Neumann regularity construction](MATHLIB_NEUMANN_REGULARITY.md), the actual barrel limit and the [Gaussian upper proof](MATHLIB_GAUSSIAN_UPPER.md), it closes the exact original theorem. Reflected-process and optional Poisson statements remain unproved outside the selected route.

| File | Purpose |
|---|---|
| [proofs/detailed_proofs.tex](proofs/detailed_proofs.tex) | Canonical detailed mathematical proof, including the final assembly |
| [proofs/detailed_proofs.pdf](proofs/detailed_proofs.pdf) | Built proof supplement |
| [READY_ROUTE.md](READY_ROUTE.md) | Current selected dependency order; use this for implementation |
| [proofs/ready-route.json](proofs/ready-route.json) | Machine-readable selected proof closure |
| [proofs/dependency-instantiations.json](proofs/dependency-instantiations.json) | Reviewed applications supplying conditional premises |
| [CONTRACTS.md](CONTRACTS.md) | Exact weak forms, signs, measures, parameter order and final target |
| [AUTOFORMALIZATION_STEPS.md](AUTOFORMALIZATION_STEPS.md) | Proof-step contracts, including optional alternatives |
| [proofs/proof-step-plan.json](proofs/proof-step-plan.json) | Exact statements, proofs, proposed files and acceptance conditions |
| [CURRENT_PROOF_PATH.md](CURRENT_PROOF_PATH.md) | Crosswalk from original graph nodes to current replacements |
| [AGENT_PROMPT.md](AGENT_PROMPT.md) | Handoff for the later, separately authorized formalization stage |
| [REUSE.md](REUSE.md) | Existing target definitions and earlier checked supporting results |
| [QA.md](QA.md) | Document and package checks, separate from mathematical readiness |
| [web/index.html](web/index.html) | Original navigable blueprint and its historical dependency graph |
| [print/print.pdf](print/print.pdf) | Original blueprint with the current reading contract |

The original graph retains 115 nodes and a 44-module proposed plan. Its broad analytic-input statuses are historical, not the current preparation score. The selected route uses 31 proposed modules and excludes the unused stochastic packages. Filenames are proposed destinations; this work creates no implementation files. No formal-completion markers are present.

All original source hashes and the Mathlib pin are preserved in `manifest.json`. The focused `MATHLIB_*.md` records and fifteen `proofs/mathlib-*-source.txt` files document the primitive source checks. Source inspection and successful document builds are not kernel verification.

## Rebuild the documents

From the project root:

```sh
python3 blueprint/tools/index_proof_expansions.py
python3 blueprint/tools/build_proof_step_plan.py
python3 blueprint/tools/build_ready_route.py
python3 blueprint/tools/build_blueprint.py
python3 blueprint/tools/validate.py
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=blueprint/proofs/build blueprint/proofs/detailed_proofs.tex
```

From `blueprint/src`, with the documented plasTeX, Graphviz and TeX tools available, run `plastex --config=plastex.cfg web.tex` and `latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../print print.tex`. Then use `blueprint/tools/package_blueprint.py` and verify the archive. Historical milestone scripts are not rebuild commands.

When formalization is authorized, preserve exact definition names while separating reusable definitions from the final theorem to avoid importing the unfinished Showcase theorem into its own proof. Implement the selected mathematical route, check exact types and axioms, and repair any newly discovered issue explicitly. Mathematical readiness does not substitute for that later work.
