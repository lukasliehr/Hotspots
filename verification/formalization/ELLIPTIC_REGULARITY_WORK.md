# Completed finite elliptic regularity — unit125

**Verified coverage: 125/204 (61.3%).** Full pinned remote audit completed
2026-09-08T22:34:36.078137+00:00: 9,841 root build jobs and 10,661 support
axiom declarations passed. Original definitions and both final conclusions
are unchanged. The final main theorem remains unfinished.

Entry module: `HotSpots/Foundations/LocalWeightEllipticRegularity.lean`.
Both `local_weight_neumann_finite_estimate` and
`local_weight_finite_spectral_estimate` are proved for a weight smooth and
positive only on a neighborhood of the closure. The full evidence and all
67 new modules are recorded under `prop:neumann-elliptic-finite-regularity`
in route-progress.json. Receipts: checkpoint-125-audit.log, checked-state.json,
foundations-axioms.log, build.log. The earlier targeted log is
elliptic-last-check.log.

Final construction after the historical notes below: ChartJacobian and
ChartEllipticMatrix prove the exact inverse/adjoint matrix identities;
ChartEllipticBounds derives compact uniform ellipticity of w(Tx) B B*.
ChartNeumannTransport pushes all compactly supported chart H1 tests into
the original domain. Boundary/InteriorChartRegularity apply the actual
finite-order induction. FiniteChartWeakOrder assembles the arrays using the
constructed finite partition and extensions. NeumannFiniteEstimate proves
the global bound by closed graph. WeightedNeumannEquation translates the
actual weighted form, and FiniteSpectralPowers/FiniteSpectralRegularity prove
the exact iterated finite-power estimate. PositiveSmoothWeightExtension
extends log(weight) and exponentiates; LocalWeightEllipticRegularity passes
both estimates back to the original local weight.

The following chronological development notes are historical. Statements
there that the audit is pending or the count is124 are superseded above.

---

# Active finite elliptic regularity construction

Unit 124 is fully audited and published as 0c86cacbb305b25b78533b3b4959eef70af2002a.
Verified coverage remains **124/204 (60.8%)**. The user asked to continue until
full formalization, so do not stop at this checkpoint. Next unit is
`prop:neumann-elliptic-finite-regularity`, detailed_proofs.tex around 9007.

Compile only via verification/remote_check.py, on
lukas@lemma.farm:/home/lukas/HotSpots. One check at a time and follow its PTY
to exit before another sync. No dependencies or local Lean compilation.
Targeted builds do not increase the proof-unit count. All new higher-order
files must remain frozen during the next full audit.

The complete second-order estimates are BoundaryH2Estimate and
InteriorH2Estimate. Their Coefficients records include only given C1 bounds
and uniform ellipticity; Solution records contain actual H1/L2 data and the
full weak equation. They return actual order-two WeakArray.graph elements.

Active approach for differentiating the full-test boundary equation:
Use an arbitrary admissible H1 test on a smaller half box, extend it to the
half space using its compact scalar support, and insert its negative backward
tangential difference into the original full-test equation. Exact invariant-
domain difference integration by parts gives the forward quotient equation.
Pass strong local quotient limits against the fixed L2 test and its gradient.
This directly retains all H1 boundary tests, without assuming trace regularity
or a differentiated boundary condition. Once u is H2 and coefficients are C1,
every component of W=A Du-G is H1 and its tangent derivative is the actual
product-rule expression; subtracting the coefficient derivative yields the
new source G_a=partial_a G-(partial_a A)Du. Iterate local regularity and recover
the remaining pure normal high derivative from the distribution equation.

Current new files:
- LocalDifferencePairing: halfBox_raw_pairing_tendsto, targeted passed. Strong
  scalar quotient convergence against any fixed L2 test on a smaller halfbox.
- BoundaryAdmissibleShift: arbitrary admissible H1 test extends to halfspace;
  backward quotient has compact support inside larger box. Targeted passed
  as dependency in the previous run.
- BoundaryFluxDifferenceIdentity: FluxEquation and exact difference_identity
  for all original H1 admissible tests. Targeted compilation passed, including the scalar-inner orientation fix.
- VectorDifferencePairing: finite coordinate inner expansion and vector
  quotient convergence against L2 tests, using actual coordinate gradients.
  Targeted compilation passed.

Additional checked modules:
- BoundaryFluxDifferentiation: FluxEquation.tangent retains every full H1
  test by strong quotient limits; Solution.full_flux_equation identifies the
  original flux equation. Targeted passed.
- BoundaryPDERestriction: actual WeakEquation restriction using zero-extended
  admissible tests, with Coefficients.restrict and Solution.restrict. Passed.
- SecondArrayGradient: actual order-two weak array gives actual H1 gradient
  coordinates, identified by uniqueness. Passed.
- WeakGradientFiniteSum and WeakGradientSymmetry: full H1 finite sums and
  AE symmetry of the actual Hessian. Passed.
- BoundaryFluxGradient: actual H1 gradients of every row of A Du-G from C1
  coefficient products and H1 Du coordinates. Passed.
- CoordinateVectorField: rawAssemble, its exact coordinates and L2 membership;
  coordinate_apply; vectorPartial of a family of gradients. Passed.
- BoundaryTangentSource: written; first check in progress. Defines the actual
  tangentCorrection=(partial_a A)Du, tangentSource=partial_a G-correction,
  proves source L2 membership, fluxGradient_direction and Hessian symmetry
  identifies vectorPartial H e_a with the actual gradient H_a.

Next: finish BoundaryTangentSource, combine with FluxEquation.tangent to give
WeakEquation for partial_a u with principal A and data partial_a f, tangentSource.
Construct finite higher weak orders and norm estimates, transport actual
smooth weighted Neumann equations through finite graph charts, and derive
global estimates and finite spectral-power estimates. No piece of this unit
is counted until the full unit is proved and fully audited.

Potential norm simplification: once actual finite-order membership is proved,
the closed graph theorem may bound the unique regularity map from the closed
linear space of original equation/data tuples. This is only a plan, not an
assumed estimate. Actual finite product rules already exist for globally
smooth coefficients localized on bounded domains (SmoothCoefficientLocalization,
FiniteCutoffOperator). LocalSmoothCoefficient constructs actual global smooth
extensions near compact sets.

RegularLevelGraph currently gives ContDiffAt infinity at the base point.
Do not silently treat this as infinity regularity on one neighborhood; either
work with finite orders and shrinking, or prove the stronger local smooth
implicit-function statement. Mathlib ImplicitContDiff currently only exposes
ContDiffAt in the wrapper. See its actual underlying inverse function data.

Recent targeted output: elliptic-last-check.log. Unit124 full receipts are
checked-state.json and checkpoint-124-audit.log; current additional Lean files
make that inventory historical until the next full audit.

## Later construction update

BoundaryTangentSource passed. BoundaryTangentEquation passed: actual
Solution.tangent_equation gives WeakEquation on any smaller halfbox with
principal A, gradient H_a, scalar source partial_a f and vector source
partial_a G-(partial_a A)Du. The H_a are actual H1 gradients of the original
Du coordinates. Hessian symmetry is proved, not assumed.

RawWeakOrder and RawWeakOrderAlgebra passed: RawOrder D m f means an actual
order-m array with scalar AE agreement. It has MemLp, congruence, restriction,
truncation, the original H1 equivalence and coordinate derivative recursion.
Linear combinations and smooth coefficient multiplication preserve it.

Currently checking BoundaryOrderUpgrade and its new dependencies:
- BoundarySmoothCoefficients: globally smooth matrix entries/directional
  derivatives, plus actual smooth extension of A_dd inverse near a closed
  smaller halfbox. Ellipticity extends to the closure by continuity. A typed
  set-membership inequality was fixed; recheck in progress.
- BoundaryNormalHigherOrder: the existing actual normal-flux derivative has
  RawOrder m when f, the original Du components, the mixed Hessian entries
  have RawOrder m and G components have RawOrder(m+1). Reuses finite products
  and sums in the actual normal recovery formula, including reciprocal jets.
- BoundaryOrderUpgrade: if u and its tangential first derivatives have
  RawOrder(m+1), f has order m and G components order(m+1), all mixed Hessian
  entries have order m by derivative recursion and reverse_mixed. The normal
  formula gives the remaining entry of order m. Two derivative recursions
  yield actual RawOrder(m+2) u. This includes dimension one.

Key higher-order plan refinement: recover the entire H^m class of the normal
second derivative from the flux formula, instead of expanding a combinatorial
pure-normal m-th Leibniz formula. All non-normal Hessian entries are H^m from
tangential regularity and mixed-partial uniqueness; lower Du terms are H^m.
The same actual distribution formula and finite weak product rules establish
normal H^m. Then two RawOrder derivative recursions produce full H^(m+2).
This is equivalent to the selected route and avoids assuming an unknown
normal derivative or differentiating the boundary condition.

Next induction needs RawOrder control of tangentSource, plus construction of
a Solution for the tangent equation from those data. Restrict the original
solution to an intermediate radius where lower-order induction already gives
u one more order; its Du coordinates have the necessary RawOrder and actual
H1 gradients. G_a uses one derivative of G and smooth coefficient derivatives
times Du. Apply the induction hypothesis on a smaller radius, identify the
new scalar as the original Du_a, and apply BoundaryOrderUpgrade. The global
smooth matrix assumption will be supplied by actual localized graph/weight
coefficients; no claim for arbitrary finite C^k germs is made yet.

## Local finite-order induction now written

BoundarySmoothCoefficients, BoundaryNormalHigherOrder and
BoundaryOrderUpgrade passed targeted compilation. The order upgrade includes
the empty tangential family in dimension one.

New files currently being checked:
- BoundaryTangentSourceOrder: finite RawOrder of tangentCorrection and
  tangentSource; the first check needed explicit Finset.sum_apply before
  comparing a function sum, now fixed.
- BoundaryTangentSolution: constructs an actual Solution on an intermediate
  halfbox for partial_a u, with actual H1 gradients chosen from finite arrays,
  and source orders m, m+1. No assumed differentiated equation.
- BoundaryFiniteRegularity: Coefficients.finite_order, induction for all m.
  Base is audited H2. For the step, s=(r+R)/2 and t=(r+s)/2. The induction
  hypothesis yields u order m+2 on s; its gradient coordinates have order
  m+1. Construct each tangent Solution on t; apply the same induction
  hypothesis to get the tangential coordinate order m+2 on r. Apply the
  proved normal order upgrade for full order m+3 on r. Hypotheses are a
  globally smooth coefficient matrix with the original C1 ellipticity bounds,
  actual Solution, f order m and G components order m+1.

These files are not root-imported, not fully audited, and do not change
124/204. Next obligations after local membership: interior finite-order
analogue; quantitative local estimates; actual smooth domain charts and
weighted equation transport; global finite-order and spectral-power bounds.

## Boundary and interior membership passed

BoundaryTangentSourceOrder, BoundaryTangentSolution, BoundaryFiniteRegularity
all passed targeted remote builds. The full interior adaptation also passed
(8920 jobs): InteriorDifferencePairing, InteriorCoefficientEntries,
InteriorFluxData, InteriorSmoothCoefficients, InteriorAdmissibleShift,
InteriorFluxDifferenceIdentity, InteriorPDERestriction,
InteriorFluxDifferentiation, InteriorFluxGradient, InteriorTangentSource,
InteriorTangentEquation, InteriorTangentSourceOrder, InteriorTangentSolution,
InteriorFiniteRegularity. Interior uses all directions and one order recursion
instead of normal recovery.

Norm construction in progress: WeakArrayClosedGraphLift and
L2OperatorMultiplier passed. EllipticEquationSpace defines actual complete
closed-kernel PDE data spaces (u H1, f Hm, each G component Hm+1).
BoundaryFiniteEstimate and InteriorFiniteEstimate use actual finite_order
membership and the closed graph lift for uniform norm estimates. These are
still in their first targeted compilation cycle.

## Quantitative local estimates and actual finite atlas passed

BoundaryFiniteEstimate and InteriorFiniteEstimate passed (8960-job combined
build with InwardNormalFrame). Their dataSpace is a proved complete closed
submodule of Sobolev.graph × (WeakArray.graph m × coordinate arrays m+1).
The original full-test PDE is imposed by closed kernels. dataSolution gives
the actual raw Solution; finite_estimate has the sum of the three canonical
data norms as bound. Explicit @exists_bounded_lift arguments avoid a normed
space inference diamond; direct change to max norms avoids expensive Prod.norm_def.
EllipticEquationSpace and WeakArrayClosedGraphLift passed as dependencies.

The previous smooth-neighborhood gap has been resolved constructively:
- SmoothLocalInverse uses openness of continuous linear equivalences and
  actual inverse differentiation to give infinity smoothness on one open set.
- RegularLevelSmoothNeighborhood strengthens the original tangent graph.
- InwardNormalFrame constructs an orthogonal reflection sending e_last to
  minus the unit normal; the defining function's normal derivative is negative.
- ImplicitGraphSide uses actual strict antitonicity along real slices to
  identify the sublevel side, with no assumed graph orientation.
- InwardImplicitGraph gives the graph in Euclidean tangent coordinates.
- SmallCoordinateBox gives (closed) centered boxes within any neighborhood.
- SmoothGermExtension constructs an actual global smooth germ extension.
- RegularSublevelChart gives an actual SmoothVolumeChart centered at the
  boundary point, with exact positive-half-box sublevel equation.
- FiniteBoxAtlas packages full-radius equations; its extensionCover uses
  outer radius R/2 and covering radius R/4. Finite cover follows from actual
  compactness and local charts.
- RegularSublevelAtlas constructs the finite atlas for any bounded globally
  smooth regular sublevel. All these modules passed targeted builds.

Current work: ChartJacobian (actual inverse and transposed inverse identities)
and ChartEllipticMatrix (w(Tx) B B*, its smoothness, energy formula,
transformed pairing, and quantitative ellipticity). First compilation cycle.
Next: compact coefficient bounds, full H1 test transport through charts,
local source regularity, global finite arrays and norm estimate, actual
finite spectral-power estimate. Still 124/204; no full audit or count increase.
