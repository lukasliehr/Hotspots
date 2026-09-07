> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

# Actual Neumann regularity and the remaining lower construction

The preparation resumed on 7 September 2026. Fourteen new proof units supply a direct finite-order realization of the actual Neumann heat on the smooth convex sublevels, the sharp full-domain gradient estimate, closure strong continuity and positive-time time derivatives, uniform core/wing bounds, the actual weak barrel heat lift, and analytic transverse OU mixing. These are authored mathematical proofs, not Lean-certified results. The full main theorem remains incomplete because the finite weighted base's hot/cold heat estimates and their remaining process/identification dependencies are unresolved.

## The regularity construction

The new section in `proofs/detailed_proofs.tex` begins at `lem:local-weak-difference-quotients`. It constructs precisely the local machinery it uses:

1. Finite arrays of distributional L2 derivatives are closed complete spaces. AC slices, translated tests and Hilbert weak subsequences prove the local difference-quotient criterion. Half-box tests can meet the physical flat boundary because the original equation admits all H1 tests.
2. Inward translation and compact mollifiers prove local high-order density. A finite reflection formula, with explicitly invertible Vandermonde coefficients, matches the derivatives through order m-1 and gives an Hm extension. Repeated coordinate fundamental theorems give the sufficient H^(d+k) to Ck bound. Each finite k has a bounded linear extension; a single infinite-order extension theorem is neither used nor asserted.
3. The test `-delta_minus_h(eta^2 delta_h u)` yields tangential second-derivative bounds with constants independent of h. The distributional equation recovers the normal second derivative. General vector data G in H1 are retained so that the estimate can be iterated after tangential differentiation.
4. An induction proves all finite orders. Triangular boundary charts have determinant one and coefficient `w J^-1 J^-T`; their weak coordinate transformations are proved by Fubini and interior mollification. No general elliptic boundary theorem is imported.
5. Finite spectral sums satisfy an H^(2r) estimate in terms of the L2 norms of A^j v. Parseval and bounded scalar multipliers `z^(r+q) exp(-s z)` make their positive-time derivatives converge in these norms, without an eigenvalue-counting estimate. The finite extension operators yield classical derivatives up to the boundary. Rectangular integration of the full-test weak equation supplies the normal condition.

The Bernstein lemma now states the sufficient finite C4 extension premise. Its calculation already uses only those derivatives; this is a reduction of an auxiliary regularity requirement, not a change to `Showcase.lean`. The new realization theorem supplies that premise for the actual spectral operator. The earlier nonsmooth domain and changing-weight limits preserve the sharp constant. Thus the full Neumann estimate `Lip(S_t f) <= norm(f)_infinity / sqrt(2t)` and eigenfunction estimate `Lip(u) <= sqrt(e lambda) norm(u)_infinity` are supplied mathematically.

## Consequences actually discharged

- `lem:neumann-quadratic-moment` proves `S_t |.-a|^2 <= |.-a|^2 + (2d+2K diameter(D))t` by full-space positive-part energy testing, then passes through the already proved approximations.
- `cor:neumann-continuous-heat-discharge` applies this bound to a modulus of continuity. It proves strong continuity on C(closure D), joint space/time continuity, and bounded positive-time derivatives in C(closure D). The latter use a fixed smoothing step applied to actual L2 spectral derivatives. It does not assert classical normal derivatives at corners.
- `cor:core-wing-pointwise-discharge` uses the dimension-independent relative gradient estimate, the existing wing absorption inequality and a fixed core volume lower bound. It gives uniformly bounded full wing suprema and Lipschitz constants, uniform core convergence, and convergence of the positive maximum normalizations. Full-cylinder precompactness alone does not identify its wing limits.
- `lem:barrel-outer-zero-extension` cuts off functions in the actual outer parameter-trace kernel. Its collar error tends to zero by the AC radial identity with zero terminal trace. Zero extension then preserves both weak gradient components on the fixed cylinder.
- `prop:barrel-heat-residual-weak` uses that extension to test the ordinary base heat equation fiberwise. The first time derivatives cancel the radial Laplacian term and leave the exact residual used by the barrel comparison. This supplies the boundary calculus on a nonsmooth base without inventing a pointwise vertical normal derivative.
- `cor:barrel-uniform-heat-discharge` derives the uniform trace-average error from the gradient bound and the exact radial average `integral (1-s) d beta_p = 1/(p+1)`. It supplies uniform trace convergence, heat lifts and both signed maxima for every sufficiently large p, given an actual admissible finite weighted base.
- `lem:neumann-two-point-contraction` proves Lipschitz decay by a two-point maximum argument with a strict convex boundary barrier. `cor:actual-transverse-ou-mixing` applies it to the actual weighted Neumann heat on B_(2 sqrt n), obtaining the required `C sqrt(n) exp(-2t)` mixing bound. Invariance follows from self-adjointness and preservation of constants, independently of reflected paths.

## Dependency and source checks

The actual source pin was rechecked as `db584cd6d46c92f209a44c0f1c829460d327499d`; no Lean checker was invoked. Exact signatures and line ranges are recorded in [mathlib-neumann-regularity-source.txt](proofs/mathlib-neumann-regularity-source.txt).

| Existing primitive | Application hypotheses and use |
|---|---|
| `ContDiffAt.implicitFunction`, `contDiffAt_implicitFunction`, ImplicitContDiff.lean 55–92 | The normal derivative of the defining function is nonzero. The one-dimensional derivative block is invertible; every chosen finite positive smoothness order is available. |
| `exists_contDiff_tsupport_subset`, BumpFunction/FiniteDimension.lean 45 | Finite-dimensional Euclidean space and a neighborhood of each chart point. Choose supports compactly inside the larger chart, then normalize a finite positive sum. |
| `Matrix.det_vandermonde`, `det_vandermonde_ne_zero_iff`, Vandermonde.lean 218–234 | Real coefficients, distinct negative integers. Transpose the evaluation matrix for the reflection coefficient system. |
| `HasCompactSupport.contDiff_convolution_right`, ContDiff/Convolution.lean 423 | Locally integrable weak derivative representatives and a compact smooth mollifier. Convergence follows separately by integrating L2 translation errors. |
| `WeakDual.isSeqCompact_closedBall`, WeakDual.lean 370 | The real local L2 spaces are separable Hilbert spaces; use the existing countable-basis and Riesz argument. |
| `hasFDerivAt_of_tendstoLocallyUniformlyOn`, UniformLimitsDeriv.lean 397 | Work on the open neighborhood provided by the finite extension; derivatives converge locally uniformly and functions converge pointwise. Repeat finitely for each requested derivative order. |
| `intervalIntegral.integral_deriv_eq_sub`, FundThmCalculus.lean 1176 | Smooth compact functions on finite intervals containing their support. Fubini iterates these identities for the sufficient embedding estimate. |
| `ContinuousMap.toLp_injective`, ContinuousFunctions.lean 178 | Finite restricted measure and positivity on nonempty relatively open subsets of the domain closure. This is also proved directly using interior balls and closure density. |

The other primitives—compact continuous L2 density, Euclidean measure transport, weak-gradient uniqueness, interval weak/AC regularity, spectral forms and nonnegative convolution—are already recorded in the earlier focused source audits. The local high-order spaces and boundary estimates are explicit new deductions from those primitives; they are not represented as existing Mathlib declarations.

As an independent check of the method, Leon Simon's [Lectures on PDE, Lecture 9](https://math.stanford.edu/~lms/lecs-on-pde.pdf) treats tangential difference quotients with unrestricted boundary tests and the resulting natural Neumann condition. That theorem is not imported into this proof path.

## Quality review and exact remaining scope

The upper route was re-read first. In particular, the comparison uses a valid positive-part Dirichlet test and its L2 derivative; the finite heat integrals use coefficient identities and a positive spectral gap. No new defect was found in that bounded review. This is not a full independent review of every earlier prerequisite.

The new local proofs retain vector source terms, flat-face test admissibility, the one-dimensional case, finite extension orders, normal recovery as a distributional identity, and uniform spectral-tail bounds. The barrel argument retains the actual parameter trace, full base tests, the order p then epsilon, both boundary components and signed maximum normalization. These details are necessary; omitting them would reopen the interfaces.

Remaining work: construct the finite base's required hot/cold heat estimates, identify the limiting wing profile and complete its finite-error application, supply the reflected/killed process and stochastic-calculus dependencies still used (or replace them), and audit the full dependency chain to the unchanged target. Analytic OU mixing is now available; stationarity of an actual reflected OU path still requires construction and identification. Existing Brownian predicates and Gaussian projective-family files have been found in the pinned source, but their availability does not by itself supply continuous Brownian existence, Ito calculus or reflected SDEs.
