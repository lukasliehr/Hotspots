# Task: formalize the prepared HotSpots theorem

Implement and kernel-check both conclusions of the exact `HotSpots.main` supplied in `Showcase.lean`, using the written route in this package. Formalization is the task of this handoff; older preparation-stage instructions to wait are historical. Read `START_HERE.md` first.

Use Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`, with the supplied dependency lockfile. Work locally in the extracted project or a version-controlled copy. The author's remote SSH environment is not needed.

Read the exact target, `blueprint/CONTRACTS.md`, `blueprint/READINESS_RECHECK.md`, `blueprint/READY_ROUTE.md`, and `blueprint/proofs/dependency-instantiations.json`. Use `blueprint/proofs/ready-route.json` for the selected dependency order and `blueprint/proofs/proof-step-plan.json` for statements, proofs, proposed files and acceptance conditions. The canonical mathematical source is `blueprint/proofs/detailed_proofs.tex`.

Implement the selected 204 proof units and local definition as needed for the final theorem. The proposed granularity and module names are planning aids; preserve the mathematics while making routine implementation choices. The larger index retains unused alternatives. Reflected SDEs, stochastic calculus, diffusion identification and optional Poisson comparison are outside the selected route.

Preserve these requirements throughout:

- The exact Euclidean spaces, norms, volume measure and distributional H1-gradient definition.
- The unrestricted all-H1-test weak Neumann eigenfunction equation.
- Positive first eigenvalue and a.e. simplicity for constructed lower witnesses.
- Signed closure and frontier maxima, including positivity of the boundary denominator.
- Arbitrary first-eigenvalue multiplicity in the supremum class.
- Every sufficiently large natural dimension, obtained with one fixed base and `p=d−k`.
- The parameter order `times → alpha → detector/cutoff → tau → b → D_* → n → m → ell → p`.
- Unnormalized restricted Gaussian integrals at the specified steps, and the barrel-dimension limit before removal of heat regularization.

Separate reusable Showcase definitions into a definitions module before importing support files; retain their names and exact meanings and preserve the final theorem type. Existing supporting results in `verification/StatementAudit.lean` may be migrated after rechecking their types and axioms. They currently import Showcase and must not introduce an import cycle through the final theorem. Update the Lake library targets to include the implementation modules.

Construct the actual weak graph, form, spectrum, trace, heat and specialized transport results described by the proof. A record of desired properties is not a substitute for constructing a witness. Do not assume unavailable analytic libraries, introduce axioms for missing mathematics, or use the unfinished `HotSpots.main` as an input. Follow the explicit conditional-premise discharges; in particular, use only the upper corollary's unconditional conclusions before proving the lower construction.

Compile the smallest relevant targets, inspect the full pinned primitive types, and establish domain membership, integrability, representative compatibility, traces and parameter uniformity at their points of use. Preserve checked evidence separately from generated planning metadata. Any gap discovered during implementation must be recorded and repaired without weakening the final target.

The original preparation validators describe a snapshot with no implementation. Their success is not proof certification, and their protected-hash or unfinished-status assertions will need to remain historical or be adapted explicitly as the implementation develops. Do not change historical audit evidence to imply that newly written proofs were checked earlier.

Finish with a clean project build under the pin and an axiom/dependency inspection of the completed `HotSpots.main` and its supporting proof path. Neither conjunct may depend on `sorryAx`, unproved analytic assumptions or newly declared mathematical axioms. Report the exact build and inspection commands and results, along with any remaining unresolved obligation rather than calling a partial proof complete.
