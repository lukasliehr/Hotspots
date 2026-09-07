# Current proof routes and exact scope

The selected mathematical route is complete; read READY_ROUTE.md and READINESS_AUDIT.md first. These updates explain replacements for the original 115-node graph. A replacement need not prove every broader original statement, and no entry is a Lean completion certificate.

## input:sobolev

The later local weak-array, finite reflection and high-order embedding proofs supply the smooth-domain heat application. The actual barrel outer-zero trace kernel now extends by zero with both weak gradients to a fixed cylinder.

Detailed proof units: `lem:smooth-multiplier-explicit`, `lem:cylinder-gluing-explicit`, `prop:cylinder-parity-explicit`, `lem:barrel-ray-slices`, `prop:barrel-outer-trace-explicit`, `lem:c1-multiplier-explicit`, `lem:cylinder-entrance-zero`, `lem:convex-local-volume`, `lem:convex-voronoi-cells`, `prop:convex-averaging-nash`, `thm:convex-nash-explicit`, `prop:bounded-gradient-representative`, `lem:fixed-domain-uniform-upgrade`, `lem:compact-interior-approximation`, `lem:weighted-local-green`, `lem:dirichlet-order-ideal`, `lem:local-weak-difference-quotients`, `lem:finite-box-extension-embedding`, `lem:barrel-outer-zero-extension`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## input:spectral

The specified compact forms now have positive-a.e. simple lowest mixed states; cylinder parity is proved at the graph and weak-equation level. Every actual full Neumann and constructed mixed cylinder eigenfunction is now essentially bounded, with an explicit fixed-domain constant and no simplicity assumption. A local exponential barrier supplies strict interior positivity when a continuous nonnegative representative exists. A finite essential gradient bound gives that representative and an individual positive maximum normalization. The unweighted compact-test Dirichlet energy norm also has an explicit Riesz Poisson inverse with positivity, order preservation and the norm bound 1/lambda_D. The later actual Neumann regularity theorem now supplies the full-gradient and closure-continuity premises; see MATHLIB_NEUMANN_REGULARITY.md.

Detailed proof units: `thm:lowest-simple-explicit`, `lem:parity-eigen-explicit`, `cor:barrel-mixed-realization-explicit`, `cor:eigenfunction-essential-bound`, `lem:exponential-ball-barrier`, `prop:positive-ball-propagation`, `thm:continuous-weak-strong-minimum`, `cor:ground-pointwise-bridge`, `prop:dirichlet-poisson-inverse`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## prop:core-eigenpair

The later actual gradient theorem and core-wing application now discharge the pointwise representative, strict interior positive-half orientation and signed maximum-one normalization for the actual core spectral state.

Detailed proof units: `thm:lowest-simple-explicit`, `prop:cylinder-parity-explicit`, `lem:parity-eigen-explicit`, `cor:core-parity-gap-explicit`, `cor:core-spectral-discharge`, `prop:positive-ball-propagation`, `thm:continuous-weak-strong-minimum`, `cor:ground-pointwise-bridge`, `cor:odd-eigenfunction-normalization`, `cor:core-wing-pointwise-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:barrel-mixed

Interpret zero outer trace as the kernel of the constructed parameter trace. The anchored radial inequality gives the exact p/(8T) bound on this space. Its nonnegative lowest state becomes pointwise positive in the interior if a continuous representative or a finite gradient bound is supplied.

Detailed proof units: `lem:barrel-ray-slices`, `lem:radial-anchored-explicit`, `prop:barrel-outer-trace-explicit`, `cor:barrel-mixed-realization-explicit`, `cor:ground-pointwise-bridge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:comparison

For the barrel use the actual trace kernel and its gap to test the negative part. On the pure wing, use its actual entrance-trace kernel and the proved scalar Gaussian mixed gap. A separate compact-test local comparison is now proved by an exponential ball barrier and exact positive-part energy testing.

Detailed proof units: `prop:barrel-comparison-explicit`, `cor:barrel-residual-comparison-explicit`, `prop:wing-comparison-explicit`, `lem:compact-interior-approximation`, `lem:weighted-local-green`, `lem:exponential-ball-barrier`, `prop:positive-ball-propagation`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:barrel-barrier

Use the explicit radial Laplacian and the proved radial Green identity for mixed graph tests; the parameter conditions on p are explicit.

Detailed proof units: `lem:barrel-radial-green-explicit`, `prop:barrel-barrier-control-explicit`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:trace-control

The actual dimension-independent eigenfunction gradient bound and radial barrier give Lip(q_p)<=C Q_p. Averaging the pointwise radial Lipschitz error gives norm(q_p-gbar_p)_infinity<=C Q_p/sqrt(p), using integral(1-s)d beta_p=1/(p+1).

Detailed proof units: `prop:barrel-outer-trace-explicit`, `prop:barrel-barrier-control-explicit`, `cor:barrel-trace-average-l2`, `cor:barrel-uniform-heat-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:trace-limit

The new uniform trace-average estimate, bounded L2 averages and a normalized compactness contradiction bound Q_p. The oriented spectral average limit then gives uniform convergence of the outer trace.

Detailed proof units: `cor:barrel-trace-average-l2`, `cor:barrel-uniform-heat-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:regularized-lift

The actual regularized heat composition is a full graph pair with the continuous outer trace. Its exact weak residual and the already constructed mixed comparison apply on nonsmooth bases without a classical vertical normal derivative.

Detailed proof units: `cor:barrel-residual-comparison-explicit`, `cor:neumann-continuous-heat-discharge`, `lem:barrel-outer-zero-extension`, `prop:barrel-heat-residual-weak`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## prop:barrel-heat

The actual gradient and trace estimates, the new weak residual and closure strong continuity discharge every heat-regularity premise in the existing p-then-epsilon comparison.

Detailed proof units: `cor:barrel-residual-comparison-explicit`, `prop:barrel-heat-residual-weak`, `cor:barrel-uniform-heat-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:core-variance

Replace this node's original use of lem:strong-gap by the Gaussian-ball polar proof and small logarithmic-gradient perturbation. The actual core marginal has m_n tending to 1/2, and the resulting anisotropic variance error is at most C_star/sqrt n. The statement concerns every actual weak H1 pair.

Detailed proof units: `lem:gaussian-radial-gap`, `lem:gaussian-radial-moment`, `prop:gaussian-ball-gap`, `lem:c1-multiplier-explicit`, `prop:small-log-gradient-gap`, `prop:core-marginal-direct`, `prop:core-variance-explicit`, `cor:core-variance-rate`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:strong-gap

Only the one-dimensional curvature theorem is supplied here. Its proof uses the actual interval spectrum and a differentiated eigenfunction identity.

Detailed proof units: `lem:interval-curvature-gap`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## def:core

Use the explicit primitive-of-a-bump transition and product formula to construct Theta with the hot region and uniform cold plateaus.

Detailed proof units: `lem:core-cutoff-construction`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:core-derivatives

Use the displayed S1,S2,K1,K2 on the larger ball of radius 3 sqrt n. The written proof supplies both a.e. Hessian bounds and separate bounds on every piece of every affine line.

Detailed proof units: `lem:core-cutoff-construction`, `lem:core-cutoff-bounds`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:core-convex

Choose D_star>K1^2/2 and n>=(A+1)K2. Partition every segment at the finite coordinate breaks, complete the square and verify the upward x=0 derivative jump. This proves convexity and Lipschitz continuity on a neighborhood of the closed core.

Detailed proof units: `lem:core-cutoff-bounds`, `lem:core-convex-explicit`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:core-mass

Apply fixed Gaussian concentration to hot-box failure; Markov gives a conditioning denominator at least 7/8. This gives fixed C,c>0 and p_n<=C exp(-c n) for every n>=1.

Detailed proof units: `lem:core-mass-explicit`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:core-extension

Use E(z)=min over the closed core of V(a)+L*norm(z-a). Compact minimization and the triangle inequality prove attainment, agreement, convexity, global Lipschitz continuity and reflection invariance.

Detailed proof units: `lem:core-extension-explicit`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## def:wings

Use the explicit larger-ball bound on m, the positive shifted extension and the actual maximum potential.

Detailed proof units: `lem:wing-geometry-explicit`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:wing-convex

Use the completed-square supremum formula, monotone composition and the explicit pure-region constant fixed before ell. The proof also supplies nondecreasing potential along every wing fiber.

Detailed proof units: `lem:wing-geometry-explicit`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:wing-gap

Derive the scalar mixed gap from the actual interval ground state tested against z-a, retaining the nonnegative terminal boundary contribution. Apply it to a.e. AC fibers.

Detailed proof units: `lem:wing-gaussian-gap`, `lem:cylinder-entrance-zero`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:wing-sup

The actual full Neumann gradient estimate now supplies the ell-independent relative Lipschitz premise in prop:wing-bound; its proved barrier and absorption give the required wing supremum bound.

Detailed proof units: `lem:cylinder-entrance-zero`, `prop:wing-comparison-explicit`, `lem:wing-barrier-explicit`, `cor:core-wing-pointwise-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:wing-upper

Approximate the odd weak core eigenfunction by odd ambient smooth functions. For each fixed approximation let ell tend to infinity, then let the approximation error tend to zero.

Detailed proof units: `lem:wing-gaussian-tail`, `lem:wing-odd-rayleigh`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## prop:wing-spectrum

The dimension-independent relative gradient bound and existing wing absorption estimate bound full probability-L2-normalized suprema and Lipschitz constants. The actual signed core L2 limit upgrades uniformly; full maxima converge before positive normalization.

Detailed proof units: `lem:wing-gaussian-tail`, `prop:wing-mass-energy`, `lem:wing-odd-rayleigh`, `prop:wing-core-compactness`, `thm:wing-spectral-l2`, `cor:wing-simple-odd`, `lem:fixed-domain-uniform-upgrade`, `cor:ground-pointwise-bridge`, `cor:odd-eigenfunction-normalization`, `cor:core-wing-pointwise-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## input:heat

The actual smooth-domain Neumann heat realization is now constructed from local weak tests and finite spectral sums. This discharges the sharp full-Neumann gradient estimate. A quadratic moment inequality gives closure strong continuity; splitting off a positive smoothing step gives all positive-time derivatives in C(closure D). The weak barrel heat residual is supplied separately.

Detailed proof units: `lem:convex-local-volume`, `lem:convex-voronoi-cells`, `prop:convex-averaging-nash`, `thm:convex-nash-explicit`, `lem:heat-l1-explicit`, `lem:heat-energy-derivative`, `lem:nash-scalar-decay`, `prop:heat-one-two-explicit`, `prop:heat-two-infinity-explicit`, `cor:eigenfunction-essential-bound`, `prop:bounded-gradient-representative`, `lem:hilbert-weak-subsequence`, `prop:inner-domain-resolvent`, `lem:weight-resolvent-bound`, `lem:uniform-euler-heat`, `thm:actual-heat-stability`, `lem:smooth-convex-potential`, `lem:smooth-convex-exhaustion`, `lem:inner-lipschitz-limit`, `lem:convex-parabolic-comparison`, `lem:smooth-neumann-bernstein`, `cor:gradient-smooth-reduction`, `lem:dirichlet-heat-order`, `lem:spectral-heat-time-derivative`, `lem:positive-part-square-derivative`, `lem:local-weak-difference-quotients`, `lem:finite-box-extension-embedding`, `lem:neumann-boundary-h2`, `prop:neumann-elliptic-finite-regularity`, `thm:actual-neumann-finite-smooth-realization`, `cor:actual-neumann-gradient-discharge`, `lem:neumann-quadratic-moment`, `cor:neumann-continuous-heat-discharge`, `lem:neumann-two-point-contraction`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:gradient

The local finite-order regularity theorem supplies the actual C4 representative used by Bernstein. The existing inner-domain then weight limits now give the full sharp gradient estimate and Lip(u)<=sqrt(e lambda) norm(u)_infinity without a missing realization premise.

Detailed proof units: `cor:eigenfunction-essential-bound`, `prop:bounded-gradient-representative`, `lem:fixed-domain-uniform-upgrade`, `lem:smooth-convex-potential`, `lem:smooth-convex-exhaustion`, `lem:inner-lipschitz-limit`, `lem:convex-parabolic-comparison`, `lem:smooth-neumann-bernstein`, `cor:gradient-smooth-reduction`, `thm:actual-neumann-finite-smooth-realization`, `cor:actual-neumann-gradient-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## bridge:extrema

Actual closure representatives and the exact isometry preserve signed closure/frontier maxima. The final assembly retains positive denominator and real-supremum boundedness checks.

Detailed proof units: `cor:eigenfunction-essential-bound`, `prop:bounded-gradient-representative`, `cor:odd-eigenfunction-normalization`, `lem:representatives`, `lem:continuous-zero-dirichlet`, `thm:first-frontier-signs`, `lem:interval-first-cosine`, `prop:cube-ratio-one`, `cor:ratio-basics-discharge`, `cor:actual-neumann-gradient-discharge`, `cor:core-wing-pointwise-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:weight-stability

The fixed-domain relative-weight resolvent estimate and uniform Euler approximation prove operator-norm convergence of the actual heat operators at every fixed positive time, independently of eigenfunction stability. Convex Lipschitz potentials have an explicit smooth convex approximation with uniform relative weight error. The later actual Neumann regularity theorem now supplies the full-gradient and closure-continuity premises; see MATHLIB_NEUMANN_REGULARITY.md.

Detailed proof units: `lem:weight-resolvent-bound`, `thm:actual-heat-stability`, `lem:smooth-convex-potential`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## input:ratio-basics

The compact-test closure inside the actual graph has a coercive bound and an actual Dirichlet ground state with positive mean. Real sine/cosine wave testing and finite-dimensional independence prove lambda_N<lambda_D for d>=2. A nonpositive signed frontier maximum would put the nonzero positive part of a continuous first Neumann state in that closure with quotient lambda_N, a contradiction. Treat d=1 by the explicit interval cosine formula. Tensorized interval variance and full smooth graph density verify an actual cube eigenfunction with ratio one in every positive dimension. Closure continuity is already a hypothesis of the exact Showcase ratio witness, so this route needs no missing heat regularity theorem.

Detailed proof units: `lem:dirichlet-graph-explicit`, `lem:continuous-zero-dirichlet`, `prop:dirichlet-first-explicit`, `lem:plane-wave-green`, `lem:finite-plane-wave-independence`, `thm:first-neumann-strict-dirichlet`, `thm:first-frontier-signs`, `lem:interval-first-cosine`, `lem:cube-variance-explicit`, `prop:cube-ratio-one`, `cor:ratio-basics-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## bridge:euclidean

Use the existing detailed isometry proof with its new individual contract: transport every compact gradient test, every unrestricted Neumann test, positive-eigenvalue competitors, a.e. simplicity, and the exact closure/frontier value sets. Put this elementary result in EigenfunctionBoundary before the cube and one-dimensional ratio applications; the later assembly imports it.

Detailed proof units: `lem:isometry`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## input:upper

Use the direct actual Gaussian Dirichlet-heat route for eventual dimension-only boundedness and the required sqrt(e) upper asymptotic. The broader low-dimensional bound and optional Poisson comparison are unused.

Detailed proof units: `prop:dirichlet-poisson-inverse`, `prop:subcritical-dirichlet-solution`, `prop:neumann-dirichlet-majorant`, `lem:volume-inertia-bound`, `lem:dirichlet-heat-order`, `lem:spectral-heat-time-derivative`, `lem:positive-part-square-derivative`, `lem:gaussian-domain-integral`, `prop:dirichlet-gaussian-domination`, `lem:gaussian-volume-concentration`, `lem:dirichlet-heat-block-bound`, `prop:dirichlet-heat-resolvent-integral`, `prop:subcritical-bound-from-heat`, `thm:convex-upper-gaussian`, `cor:upper-gaussian-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## cor:final-limit

The actual simple lower witnesses belong to the unrestricted-multiplicity ratio set. Intersect their tail with the fixed nonempty boundedness tail and the upper-estimate tail before applying real-supremum laws.

Detailed proof units: `cor:upper-gaussian-discharge`, `thm:analytic-main-assembly`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:heat-residual

Extend actual outer-zero test pairs by zero to the fixed cylinder and apply the full-test ordinary base heat identity fiberwise. Radial differentiation cancels the first time derivative and gives the exact residual with bounded positive-time second derivative.

Detailed proof units: `cor:neumann-continuous-heat-discharge`, `lem:barrel-outer-zero-extension`, `prop:barrel-heat-residual-weak`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:barrel-maxima

Use the supplied uniform barrel heat lift on the fixed pullback, radiality and both boundary components. The full and boundary signed maxima converge, with positive normalization and a limiting denominator at least one.

Detailed proof units: `cor:barrel-uniform-heat-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## thm:barrel

The actual spectral and uniform heat constructions supply every sufficiently large p for an actual admissible base. The analytic finite-base theorem now provides that required base.

Detailed proof units: `cor:barrel-uniform-heat-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:ou-mixing

A two-point maximum argument proves Lipschitz contraction with rate 2 for the actual weighted Neumann heat on the Gaussian ball. One unit of sharp gradient smoothing and its diameter give the required C sqrt(n) exp(-2t) bound; invariance is self-adjointness plus preservation of one.

Detailed proof units: `lem:neumann-two-point-contraction`, `cor:actual-transverse-ou-mixing`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:product-projection

The actual product eigenbasis and Fubini identify the commuting fiber semigroups. The earlier three-term operator decomposition now applies with its reaction factor canceled before estimating errors.

Detailed proof units: `cor:actual-transverse-ou-mixing`, `lem:analytic-product-heat`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## input:diffusion

The selected main route uses actual variational heat throughout. Mixed/full comparison, product realization, Gaussian pairings and caloric barriers replace every needed transition-process argument. The general diffusion realization is unproved and unused.

Detailed proof units: `lem:analytic-mixed-comparison`.

The original path assertion remains unproved and is unused by the selected main route. Its required downstream conclusion is supplied by the listed analytic replacement; do not add the path assertion as an axiom.

## lem:cold-bound

The analytic cold proposition gives the actual uniform bound below one tenth. Choose tau first, then b=4A/tau, D_*, and the dimension tail.

Detailed proof units: `lem:analytic-mixed-comparison`, `lem:analytic-interval-survival`, `prop:analytic-cold-bound`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:normalization-lower

The product Rayleigh gap gives a small mean transverse supremum error. The analytic supersolution upgrades the upper comparison uniformly; evaluation at the actual maximum proves liminf c_n>=1.

Detailed proof units: `lem:analytic-mixed-comparison`, `lem:analytic-interval-survival`, `prop:analytic-core-normalization`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:normalization-upper

A Lipschitz-spike estimate gives c_n<=1+o(1). The weight-ratio weak identity, product Duhamel and the restricted Gaussian pairing prove the uniform hot Gaussian averages, retaining discarded mass.

Detailed proof units: `lem:analytic-mixed-comparison`, `lem:analytic-gaussian-pairing`, `prop:analytic-core-normalization`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## def:projection

Use the exact analytic construction and application in the listed proof units.

Detailed proof units: `lem:analytic-product-heat`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:hot-paths

Use the nonnegative restricted-Gaussian/OU pairing to bound integrated exceptional-set heat. This replaces the path argument in hot normalization; it does not prove a path-staying statement.

Detailed proof units: `lem:analytic-gaussian-pairing`.

The original path assertion remains unproved and is unused by the selected main route. Its required downstream conclusion is supplied by the listed analytic replacement; do not add the path assertion as an axiom.

## lem:actual-hot

The core normalization now uses a positive supersolution a_t(Q_t g+M) and the product spectral gap. This supplies the normalization conclusion directly without a uniform hot-entry path theorem.

Detailed proof units: `prop:analytic-core-normalization`.

The original path assertion remains unproved and is unused by the selected main route. Its required downstream conclusion is supplied by the listed analytic replacement; do not add the path assertion as an axiom.

## lem:cold-persistence

Use statistical distance, the actual quadratic moment and mixed/full domination to bound exceptional-set heat by Cs. Direct interval comparison gives the needed cold eigenfunction bound; path persistence is unnecessary.

Detailed proof units: `prop:analytic-cold-bound`.

The original path assertion remains unproved and is unused by the selected main route. Its required downstream conclusion is supplied by the listed analytic replacement; do not add the path assertion as an axiom.

## lem:boundary-detector

Radial monotonicity bounds boundary-start radial deficit by eight. Radially flattened explicit OU heat has residual C(1+deficit)/n; Duhamel and the variance identity give the uniform detector conclusion.

Detailed proof units: `lem:analytic-ball-moments`, `lem:analytic-boundary-detector`, `cor:analytic-transverse-estimates`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## prop:transverse-heat

All four estimates are supplied for actual ordinary Neumann ball heat: interior Gaussian comparison, uniform clipped boundary bounds, deterministic terminal clipping and the longitudinal maximum bound.

Detailed proof units: `lem:analytic-ball-moments`, `lem:analytic-interior-gaussian`, `cor:analytic-transverse-estimates`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:terminal-cold

Use the exact analytic construction and application in the listed proof units.

Detailed proof units: `cor:analytic-transverse-estimates`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## input:transport

Use the specialized radial-sign characteristic theorem and its weak commutator proof. The explicit bounded Lipschitz flow construction now supplies existence, uniqueness, continuation and Gronwall; the actual wing-profile corollary checks its full application.

Detailed proof units: `lem:bounded-flow-construction`, `cor:actual-wing-profile`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:wing-flow

Uniform precompactness, the actual weak transport identity and the supplied bounded radial-sign flow identify every cluster limit and prove whole-family convergence.

Detailed proof units: `lem:bounded-flow-construction`, `cor:actual-wing-profile`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:wing-clipping

The explicit quantitative flow comparison applies to the now identified actual wing profile, uniformly over the whole fixed ball and characteristic time interval.

Detailed proof units: `lem:bounded-flow-construction`, `cor:actual-wing-profile`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:wing-transport

Use the exact analytic construction and application in the listed proof units.

Detailed proof units: `cor:actual-wing-profile`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:heat-transfer

Uniform actual wing-profile convergence and eigenvalue convergence transfer ordinary heat on the fixed cylinder by its supremum contraction.

Detailed proof units: `cor:actual-wing-profile`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:base-interior

Use the ordinary interval quadratic moment at A+sqrt(m), localize its endpoint and apply fixed-n uniform continuity of the clipping profile before transverse heat.

Detailed proof units: `prop:analytic-wing-heat`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:base-lateral

Apply the appropriate actual transverse estimate at each fixed longitudinal coordinate, then apply ordinary longitudinal heat. This covers the whole lateral face.

Detailed proof units: `prop:analytic-wing-heat`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:base-terminal

Use interval quadratic moments uniformly in time to localize either terminal endpoint. The characteristic time tends to one, and deterministic terminal clipping gives the cold bound.

Detailed proof units: `prop:analytic-wing-heat`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:base-denominator

Positivity gives the early bound exp(lambda delta). The actual lateral and terminal estimates retain a strict late-time margin below one after finite n, m and ell choices.

Detailed proof units: `prop:analytic-wing-heat`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## prop:weighted-limit

The actual numerator and denominator estimates give the iterated lower ratio bound, with positive denominators throughout and the original signed normalization.

Detailed proof units: `thm:analytic-finite-base`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## thm:finite-base

The analytic finite-base theorem chooses actual finite n, m and ell with every strict ratio, eigenvalue and simplicity requirement. The convex Lipschitz potential and the entire base are fixed before p varies.

Detailed proof units: `thm:analytic-finite-base`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:barrel-upper

Lift the base weak pair by smooth approximation and fiber Fubini, center by the changing marginal, and use the actual Rayleigh characterization. The denominator tends to one.

Detailed proof units: `cor:actual-barrel-spectral-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## lem:angular-exclusion

Use the exact analytic construction and application in the listed proof units.

Detailed proof units: `cor:actual-barrel-spectral-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## prop:barrel-spectrum

The actual barrel spectral application explicitly supplies geometry, marginal convergence, the lifted Rayleigh upper bound, angular exclusion, radial energy, averaged derivatives and fixed-base compactness.

Detailed proof units: `cor:actual-barrel-spectral-discharge`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## thm:assembly

The actual finite base and actual barrel give one threshold for every p beyond it. Set p=d-k, transport to the exact Showcase space and preserve all weak predicates and signed maxima.

Detailed proof units: `thm:analytic-main-assembly`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## target:main

The final analytic assembly supplies both unchanged main conclusions as a written mathematical proof. READY_ROUTE.md and dependency-instantiations.json record its selected closure. No Lean proof or kernel verification is claimed.

Detailed proof units: `thm:analytic-main-assembly`.

The required mathematical specialization and its applications are supplied in READY_ROUTE.md. Broader original statements are not certified by relevance alone; unused alternatives remain outside the selected route. Formal implementation and kernel checks are deferred.

## input:stochastic

The selected main route uses no Brownian paths, Ito integral, reflected SDE, path stationarity or stochastic semigroup identification. Analytic supersolutions and heat moments supply the required lower estimates. The original stochastic package is unproved and unused.

Detailed proof units: `prop:analytic-core-normalization`, `prop:analytic-cold-bound`, `lem:analytic-boundary-detector`, `lem:analytic-interior-gaussian`, `prop:analytic-wing-heat`.

The original path assertion remains unproved and is unused by the selected main route. Its required downstream conclusion is supplied by the listed analytic replacement; do not add the path assertion as an axiom.
