# HotSpots autoformalization handoff

**Paused handoff:** Read [CONTINUATION_HANDOFF.md](CONTINUATION_HANDOFF.md)
first for the 9 September 2026 pause, verified checkpoint 125, unfinished unit
126, remote-only compilation instructions, and next proof steps. The text below describes the original preparation snapshot;
its status and machine setup instructions are historical.

This package is for implementing the prepared proof of **`HotSpots.main`** in Lean. It includes the exact target and definitions, the written mathematical proof, its selected dependency route, pinned project configuration, earlier supporting Lean lemmas, audits, source evidence, and PDFs.

The requested next task is **formal implementation and kernel verification**. Older documents saying “preparation only” or “wait until formalization is authorized” describe the stage in which they were written. They are preserved as provenance and do not impose a further preparation-only restriction on this handoff. Use `AUTOFORMALIZATION_PROMPT.md` as the task prompt for the recipient or their coding agent.

## Current status

The selected route has 204 written proof units and one local definition. The full supplement has 225 indexed statements and 217 proof contracts, including alternatives. The second mathematical review found no blocking gap. These are written-proof assessments: the main Lean theorem still contains its original `sorry`. No completed Lean implementation of the new analytic constructions is included.

## Read in this order

1. [AUTOFORMALIZATION_PROMPT.md](AUTOFORMALIZATION_PROMPT.md) — implementation task and completion conditions.
2. [Showcase.lean](Showcase.lean) — the exact problem-specific definitions and final theorem.
3. [Contracts](blueprint/CONTRACTS.md) and [second readiness review](blueprint/READINESS_RECHECK.md) — exact hypotheses, signs, measures, quantifiers and review limitations.
4. [Selected route](blueprint/READY_ROUTE.md) and [machine-readable route](blueprint/proofs/ready-route.json) — the dependency order to implement.
5. [Detailed proof source](blueprint/proofs/detailed_proofs.tex) and [proof-step contracts](blueprint/proofs/proof-step-plan.json) — exact statements, proofs, dependencies, proposed modules and acceptance conditions. [Dependency instantiations](blueprint/proofs/dependency-instantiations.json) explain the use of conditional results.
6. The focused [deterministic lower](blueprint/MATHLIB_DETERMINISTIC_LOWER.md), [Neumann regularity](blueprint/MATHLIB_NEUMANN_REGULARITY.md), and [Gaussian upper](blueprint/MATHLIB_GAUSSIAN_UPPER.md) notes, followed by the remaining source-evidence files when needed.

Use the selected route, rather than the older 115-node graph, to determine implementation obligations. Historical blocked statuses and broader reflected-process/Poisson statements are preserved, but those unused packages are not premises of the selected proof.

## Files for reading and reuse

| Material | Location |
|---|---|
| Detailed proof PDF, 144 pages | [output/pdf/hotspots_detailed_proofs.pdf](output/pdf/hotspots_detailed_proofs.pdf) |
| Blueprint overview PDF, 38 pages | [output/pdf/convex_hot_spots_blueprint.pdf](output/pdf/convex_hot_spots_blueprint.pdf) |
| Original paper source and PDF | [convex_hot_spots_sqrt_e.tex](convex_hot_spots_sqrt_e.tex), [PDF](output/pdf/convex_hot_spots_sqrt_e.pdf) |
| Refactored paper source and PDF | [convex_hot_spots_sqrt_e_refactored.tex](convex_hot_spots_sqrt_e_refactored.tex), [PDF](output/pdf/convex_hot_spots_sqrt_e_refactored.pdf) |
| Existing supporting Lean lemmas | [verification/StatementAudit.lean](verification/StatementAudit.lean); read [REUSE.md](blueprint/REUSE.md) before migration |
| Prior statement and API audit evidence | `verification/`, including logs and metadata |
| Pinned primitive excerpts | `blueprint/proofs/mathlib-*-source.txt` |
| Navigable historical graph | [blueprint/web/index.html](blueprint/web/index.html) |
| Blueprint generation and validation | `blueprint/tools/` |
| Historical authoring drafts and rendering records | `tmp/proof-expansion/` and JSON records under `tmp/pdfs/` |

The canonical current mathematical proof is `blueprint/proofs/detailed_proofs.tex`. Separate `*-addition.tex` and temporary draft files are historical records. Historical integration scripts can overwrite current preparation; they are not commands for starting formalization.

## Start on your own machine

Extract the ZIP and enter the `HotSpots-autoformalization` directory. Use your own machine and account; the original author's SSH server and home-directory paths in old logs are provenance, not prerequisites.

Before editing, verify the delivered files and the blueprint structure with Python 3:

```sh
python3 handoff_tools/verify_package.py
python3 blueprint/tools/validate.py
```

The first command compares all payload files with `HANDOFF_MANIFEST.json`. The second checks the preparation snapshot and declared graph; it is not a Lean or mathematical proof checker. Both will intentionally report differences after you modify protected source or metadata. Preserve the original extraction as a reference and make implementation changes in a working copy or version-controlled checkout.

The project is pinned by these included files:

- `lean-toolchain`: `leanprover/lean4:v4.33.0`.
- `lakefile.toml`: Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
- `lake-manifest.json`: the exact transitive dependency revisions.

With Git and the Lean `elan` toolchain manager available, use the included toolchain and lockfile. Dependencies and cached build artifacts must be downloaded; this ZIP does not bundle the Lean binaries or the full Mathlib checkout. From the extracted project root:

```sh
elan toolchain install leanprover/lean4:v4.33.0
lake exe cache get
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake build Showcase
lake env lean verification/StatementAudit.lean
lake env lean verification/tex-proof-audit/MathlibAvailability.lean
```

Confirm the displayed version and revision against the pin above. Keep the supplied dependency revisions; an unreviewed `lake update` can change the transitive lockfile. These commands are instructions for the recipient, and were not executed while assembling this ZIP. The existing main theorem is expected to report its unfinished proof, and the statement audit prints its `sorryAx` dependency. A successful build at that point verifies the starting statement and supporting checks, not the main result.

The prior `verification/run_statement_audit.py` uses the author's SSH setup. The local commands above avoid that dependency. Add the planned support library to the Lake configuration as implementation proceeds; initially the configuration only declares `Showcase`.

## Implementation and completion

Separate the exact reusable definitions from the final theorem before support modules import them. Migrate eligible `StatementAudit` lemmas to imports of those definitions. This prevents a cycle through the unfinished `Showcase` theorem. Preserve its final type and the mathematical meanings of every original definition.

Implement the selected proof units in dependency order. The recorded Mathlib source names are evidence of available primitives, not automatically valid applications: check their full types, supply admissibility and integrability obligations, and compile each small target. Record any mathematical issue and repair the written proof and dependency plan openly.

Completion requires a clean build under the pin, both original conjuncts, and axiom/dependency inspection of the final theorem and its support. There must be no `sorryAx` or newly assumed mathematical results on the final proof path. The readiness percentage and document validators cannot establish that condition.

## Package scope and integrity

All project source, proof plans, handoff documents, audit evidence, final PDFs, and authored draft records are included. Temporary page images, OS metadata, compiled caches, TeX auxiliary files and older ZIP containers are omitted. The original target, paper sources, and pinned configuration are preserved byte for byte.

`HANDOFF_MANIFEST.json` inventories and hashes this package. `PACKAGE_CHECKS.json` records the preparation validation performed for this delivery. `output/handoff-verification.json` and `output/hotspots_blueprint_manifest.json` describe the earlier blueprint ZIP and are retained only as historical delivery evidence. Use the new manifest and verifier for this package.
