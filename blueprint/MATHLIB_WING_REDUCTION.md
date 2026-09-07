> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

> **Later route update:** [MATHLIB_NEUMANN_REGULARITY.md](MATHLIB_NEUMANN_REGULARITY.md) supplies the actual finite-order Neumann heat realization, sharp gradient estimate, closure heat continuity, uniform core/wing bounds, barrel heat/maxima passage and analytic OU mixing. Earlier unresolved descriptions of those premises below are historical. The finite weighted-base hot/cold construction and remaining process/identification dependencies are still incomplete. Current stage: mathematical preparation only.

# Wing geometry, weak comparison and spectral confinement

This update supplies twelve mathematical proof units, with no Lean implementation or scaffold. It proves the actual wing eigenvalue convergence and eventual simplicity/oddness without assuming a pointwise gradient bound. Uniform convergence and normalization by a pointwise maximum remain separate obligations. The unchanged main theorem is still incomplete for the reasons recorded in READINESS_AUDIT.md.

## Existing source primitives

The actual Mathlib checkout was read at `db584cd6d46c92f209a44c0f1c829460d327499d`. [Saved excerpts](proofs/mathlib-wing-source.txt) give the revision and source statements. This was read-only source inspection; no Lean checker was run.

| Declaration | Import | Matching use and limits |
|---|---|---|
| `IsCompact.exists_isMinOn` | `Mathlib.Topology.Order.Compact` | Requires a nonempty compact set and a continuous function on it. For each ambient z, minimize `v(a)+L*norm(z-a)` over the closed core. Compactness and continuity are proved before applying it. |
| `IsCompact.exists_isMaxOn` | Same | Choose a finite bound on g_n on a larger closed ball and on the extension on the closed enlarged cylinder. These determine m and C before ell varies. |
| `abs_norm_sub_norm_le` | `Mathlib.Analysis.Normed.Group.Basic` | Generated additive version of the source declaration annotated with `to_additive`; controls the norm difference in the global Lipschitz extension argument. The proof can equally use the triangle inequality twice. |
| `intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt` | `Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts` | Ordinary smooth integration by parts with endpoint continuity and integrable derivatives. Use it for the regular interval eigenfunction. The arbitrary weak cylinder identity instead uses the already proved AC fiber/trace argument; do not describe this source theorem as a general AC theorem. |

Primary sources: [compact extrema](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Compact.lean#L230), [norm bound](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Basic.lean#L773), [integration by parts](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L60).

The earlier reduction records cover finite-dimensional integration, compact spectral primitives, actual weak graphs, convex smooth density, cylinder traces and exact parity. The present wing theorems are mathematical deductions supplied in the TeX; they are not asserted to be existing Mathlib declarations. This check does not establish that the entire main theorem can already be implemented using only existing library infrastructure.

## Replacement for the supporting-plane extension

`lem:core-extension-explicit` sets

    E(z) = min_{a in closed core} [V_n(a) + L |z-a|].

The minimum exists by the compact-extremum theorem. The Lipschitz property of V_n proves agreement on the core. Comparing a minimizer at z with one at z' gives the global Lipschitz bound. A convex combination of two minimizers lies in the core and proves convexity. Reflection invariance follows by substitution. A finite additive shift makes the extension positive on the required enlarged neighborhood, without changing the core probability law or eigenidentities. No subgradient or supporting-hyperplane existence theorem is needed.

`lem:wing-geometry-explicit` gives the actual parameter condition `m^2>=4 max g_n` on the larger ball. This ensures `1/2<=r_m<=1` there. Completing the square proves the supremum formula for Psi_m and its monotonicity in z; the maximum potential is convex, even and Lipschitz near the full closed cylinder. Choose `C^2/2` above the extension maximum before ell varies. Then the wing is pure beyond `a=C/sqrt(ell)`. Even convexity also proves that every positive-wing potential fiber is nondecreasing.

## Actual weak mixed comparison

`lem:wing-gaussian-gap` proves the scalar gap by testing an attained nonnegative interval mixed ground state against `z-a`. The terminal contribution is nonnegative and must be retained. Division by a proved positive integral gives the gap `ell/r>=ell`. Applying the inequality to the actual AC fibers yields the cylinder gap, without assuming zero-trace smooth density.

`lem:cylinder-entrance-zero` extends a graph test by zero through an interior entrance face. Its longitudinal identity follows from AC integration by parts and zero trace. Its transverse identity follows from longitudinal compact cutoffs, whose transverse derivatives vanish. Thus every pure-wing zero-entrance test is a legitimate test of the full eigenidentity.

`prop:wing-comparison-explicit` tests a supersolution with its negative part and uses the strict gap. `lem:wing-barrier-explicit` proves the weak identity for `b(z)=1+beta*z/sqrt(ell)`, including the nonnegative terminal trace integral. Comparison applies to `H*b+F` and `H*b-F`. Only the explicitly given continuous representative allows passage from the a.e. inequality to closure points. This supplies the missing weak facewise justification in the earlier barrier argument.

The transition-layer absorption in `prop:wing-bound` still assumes an ell-uniform bound `Lip(F)<=C_L*norm(F)_infinity`. Proving that bound remains necessary for the pointwise branch of the paper.

## The mass-energy estimate

`lem:wing-gaussian-tail` gives

    integral_a^L exp(-ell*z^2/(2r)) dz
      <= 3 exp(-ell*a^2/(2r))/sqrt(ell).

The constant follows from an elementary exponential comparison after rescaling; no additional Gaussian process theorem is involved. The full normalizations satisfy `0<=Z_ell-Z_0<=6 volume(B_n)/sqrt(ell)`.

For every actual full graph function, `prop:wing-mass-energy` proves

    integral_wings F^2 w_ell
      <= (2C+12)/sqrt(ell) * T(F)
         + (C^2+12C+2)/ell * integral_wings |F_x|^2 w_ell,

where T(F) is the sum of the squared attaching-face traces weighted by the fixed core face density. The actual core trace estimate bounds T(F) by a fixed multiple of core norm plus core energy.

The proof first controls the transition layer by monotonicity of the weight. On the pure wing it subtracts the entrance value on each scalar fiber, applies the anchored gap and then the relative Gaussian tail bound. The subtracted scalar trace is never assumed to have a transverse H1 derivative. This estimate rules out concentration of a bounded-energy family in a region of small weighted mass; small mass alone would not suffice.

## Spectral limit and its exact strength

`lem:wing-odd-rayleigh` approximates the weak core eigenfunction by ambient smooth functions, then takes odd parts. For each fixed approximation its full-cylinder values and gradient are bounded, so its additional wing norm and energy vanish. First pass ell to infinity, then pass the approximation index to infinity. This proves the eigenvalue upper limit without assuming any pointwise regularity of the core eigenfunction or transverse trace energy.

`prop:wing-core-compactness` applies the constructed compact core inclusion. Finite partial sums in the actual core eigenbasis recover the limiting graph membership and energy lower semicontinuity from strong L2 convergence. The mass-energy estimate preserves unit norms and zero means. A common subsequence and Cauchy-Schwarz preserve orthogonality for two eigenfunctions.

`thm:wing-spectral-l2` combines this with the core first-positive variational bound to prove eigenvalue convergence. Equality leaves only the simple first core eigenspace. `cor:wing-simple-odd` then proves eventual simplicity by contradiction using two orthonormal eigenfunctions, eventual oddness by reflection, and orientation by the positive-a.e. mixed ground state. The core restrictions converge to the fixed positive-half unit core eigenfunction in L2. In the varying weighted L2 space, the full functions converge to its zero extension as well. That zero extension is only an L2 comparison function, not an asserted H1 extension.

All statements hold for every sufficiently large real ell after fixing n and m, with the original parameter order. No claim of uniform convergence, strict positivity at every point, or maximum normalization follows from this L2 argument. The earlier pointwise spectral argument remains explicitly conditional on the required regularity and positivity facts.

## File order and remaining work

Use `Wings/Geometry.lean` for the compact-minimum extension and actual potential. Put entrance-zero graph extension in `Foundations/DomainSobolev.lean`. Put the scalar Gaussian bounds, weak comparison/barrier, mass-energy estimate and odd smooth Rayleigh tests in `Wings/Confinement.lean`. Put core compactness, spectral convergence and eventual simplicity/oddness in `Wings/SpectralLimit.lean`. These are proposed destinations for later implementation; no such Lean files are created now.

The current proof-step plan repeats the complete statements and proofs, prerequisites, contexts, proposed files and acceptance conditions. The full module graph remains acyclic. The main node graph preserves the original paper route; CURRENT_PROOF_PATH.md and the attached task records give these replacements and their remaining scope.

Remaining mathematical work includes pointwise eigenfunction/boundary regularity and uniform gradient estimates, the heat limits and stochastic construction/identification, the ensuing pointwise hot/cold and wing conclusions, and the matching upper theorem with the exact ratio-set hypotheses. Those must be supplied before the requested complete proof path can be declared ready. Lean implementation remains deferred.
