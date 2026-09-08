# Local weak derivative unit — completed

`lem:local-weak-difference-quotients` is now fully audited. Verified coverage
is **122/204 (59.8%)**. The full remote audit completed at `2026-09-08T19:34:52.666239+00:00`:
9,638 build jobs and 8,843 support declarations, with only the three allowed
axioms. All 61 new modules are imported through `HotSpots.lean`. Original
`HotSpots.main` remains unfinished. This is a continuation record, not a stop.
The publication threshold remains 124. Next: finite extension and embedding.

## Main established APIs (targeted compilation, not full audit)

- `WeakPartial`, `WeakPartialGraph`: one actual directional L2 weak derivative,
  uniqueness, a closed complete scalar-pair graph, and closure under limits.
- `FiniteWeakArrays`: finite ordered coordinate words through m, a closed
  Hilbert graph, exact sum-of-squares norm, scalar-root injectivity.
- `CoordinateWeakGradient`, `FirstWeakArray`, `L2CoordinateReconstruction`:
  exact original H1 coordinate equivalence and reconstruction of both original
  graph components in both directions.
- `WeakTestDerivatives`, `WeakPartialCommutation`, `IteratedWeakTests`,
  `WeakArrayDistributions`: actual differentiated tests, all finite word
  distribution identities and equality of permuted derivative components.
- `L2TranslationAverage`: `lineAverage` (renamed from `average` to avoid a
  collision with the already audited `L2Averaging.average`), contraction and
  strong continuity at zero as an L2-valued line integral.
- `L2DifferenceOperators`: literal ambient difference quotient, representative
  identity, translation composition/isometry and exact adjoint test identity.
- `L2LineAverageRepresentative`: determinant-one line sampling by Fubini,
  actual scalar representative of `lineAverage`, and Jensen inequality.
- `IntervalDifferenceQuotient`, `IntervalDifferenceRepresentative`: actual
  AC line identity for both signs of the increment and arbitrary AE representatives.
- `CylinderDifferenceIdentity`, `CylinderDifferenceBounds`,
  `CylinderDomainDifference`: apply the actual AC slices, then Fubini/Jensen
  and translation continuity. The transverse set is not shrunk. Domain-class
  bounds use the original axial derivative norm exactly.
- `L2LocalDifference`, `L2ExtendedDifference`: actual restricted and
  zero-extended scalar quotients; no derivative of a zero extension is claimed.
- `SmoothDifferenceQuotient`, `WeakTestDifferenceLimit`: actual compact smooth
  test quotients converge strongly; exact local translated-test pairing and limit.
- `WeakDifferenceConverse`: actual weak Hilbert subsequence extraction from
  bounded quotients, all compact identities, and the same derivative norm bound.
  `exists_on_convex_of_difference_bound` uses the constructed scalar spectrum.
- `LocalDifferenceConverse.exists_of_uniform_local_bound`: constructs the
  increment sequence from `RealLine.endpointSequence`, with the actual original
  raw domain representative in the resulting weak derivative.
- `WeakPartialRestriction`, `WeakPartialExhaustion`: overlap uniqueness and
  construction of one derivative from a compact exhaustion with a common norm
  bound. The latter accepts a Hilbert basis; the actual convex basis is available.
- `CoordinateRectangles`, `RectangleCylinderChart`, `RectangleWeakChart`:
  original-coordinate rectangles; exact permutation and translation to a
  cylinder; actual restricted measure transport and weak gradient transport.
- `RectangleDifferenceIdentity`, `RectangleDifferenceBounds`,
  `L2CoordinateExtension`: exact coordinate AC identity, norm bound and strong
  limit for any smaller rectangle. Only the differentiated coordinate needs a
  strict margin; scalar derivative projection commutes with zero extension.
- `CoordinateBoxes`, `HalfBoxDifference`, `BoxDifferenceRepresentatives`:
  literal half box with the LAST coordinate in (0,R), exact tangential
  r+abs(h)<R estimate, strong convergence, actual bounded-quotient converse on
  the entire smaller half box, interior full-box forward results, and literal
  quotient representative identities.
- `FiniteWeakArrayOrders`: truncation and an actual coordinate derivative array
  of one lower order; commutation verifies the derivative array edges.
- `WeakWordOrder`: `HasWord`, `HasOrder`, uniqueness, concatenation and exact
  equivalence to the finite-array graph. Choices of word derivatives are shown
  compatible by uniqueness.
- `WeakOrderRecursion`: finite order iff all first coordinate derivatives have
  one lower order, plus closure under addition.
- `WeakPartialProduct`, `FiniteWeakCutoff`: actual first weak product rule;
  compact smooth coefficients (represented as `Sobolev.Test univ`) preserve
  every finite order by induction. `SmoothCutoff.exists_array` produces an
  actual array with the exact scalar product class.
- `FiniteCutoffOperator`: actual continuous linear map on finite arrays, exact
  scalar identity and a norm bound. Closedness uses scalar-root uniqueness.
- `LastCoordinates`, `GraphShear`: literal last-coordinate splitting and the
  map adding gamma(y_prime) to the last coordinate. Actual homeomorphism,
  volume preservation by Fubini/skew products, restricted integral transport
  and smoothness are proved.

## Completed graph transport and extension

- `WeakSupportedExtension`, `WeakSupportLocality`: extension within the
  original domain across artificial chart edges. Gradient support follows
  from scalar support and weak-gradient uniqueness.
- `SmoothVolumePullback`, `VolumePullbackLimit`, `WeakVolumePullback`,
  `BoundedVolumePullback`: actual classical chain rule, operator-field error
  bound, interior mollification, compact-test exhaustion, and bounded weak
  pullback on the full domain. The bound does not deteriorate at its boundary.
- `GraphShearDerivative`, `GraphShearWeak`, `GraphShearInverse`: exact normal
  and tangential formulas and the inverse shear with negative graph function.
- `SmoothCoefficientLocalization`, `LocalSmoothCoefficient`: replace a smooth
  coefficient by a compact smooth one on a bounded domain; a locally smooth
  coefficient has an actual global smooth extension near a compact set.
- `WeakOrderGradient`: reconstruct an actual H1 gradient whose coordinate
  classes retain the lower finite order.
- `GraphShearFinite`, `GraphShearOperator`: iterate the actual first chain
  rules, obtaining a bounded linear map on the complete finite-array spaces.
- `ChartSupportedTest`, `HalfBoxChartTest`: push an H1 test through the chart
  and extend by zero within the original domain. Support may reach the flat
  physical face; it only avoids the artificial full-box edges.
- `BoxDerivativePatching`: interior full-box converse and convex-domain
  exhaustion patching using the actual countable Hilbert basis.
- `FirstWeakArrayNorm`: exact equality of the order-one array and H1 norms.

Next work follows `lem:finite-box-extension-embedding` at line 8847 of the
written proof. Do not count any part of that unit before all four acceptance
conditions are proved and a new full audit passes. Compile only through the
remote wrapper, one build/check at a time. Freeze all Lean sources during a
full audit. Preserve the exact original definitions and both final conclusions.
