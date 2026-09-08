# Completed boundary and interior H2 estimate

**Verified: 124/204 (60.8%).** Unit `lem:neumann-boundary-h2` is complete.
Full remote audit: 2026-09-08T21:48:26.331822+00:00.
All 10,109 support declarations passed; the root build completed 9,774 jobs.
No original definition or final conclusion was changed. Main remains unfinished.

Entry points:
- `BoundaryPDE.Coefficients.boundary_h2` in BoundaryH2Estimate.lean.
- `InteriorPDE.Coefficients.interior_h2` in InteriorH2Estimate.lean.

Both return an actual order-two WeakArray.graph with scalar AE agreement and
an H2 norm estimate in terms of the original H1/L2 data. Boundary dimension
n+1 includes dimension one. Matrix symmetry is unnecessary. The boundary
weak equation permits H1 tests meeting the flat face; the interior equation
uses only H1 tests compactly supported inside the full box.

The full semantic argument and file mapping are in route-progress.json.
The source hashes are in checked-state.json. Targeted output in
boundary-last-check.log is historical; checkpoint-124-audit.log contains the
full audit output. Compilation is remote-only through remote_check.py.

Proof construction:
1. Raw quotients, invariant-domain integration by parts, actual cutoff tests.
2. Shifted coefficient expansion, actual L2 energy bound, scalar absorption.
3. Converse quotient construction of all tangential derivatives; reversal
   of mixed partials by compact-test commutation.
4. Actual C1 weak product rule via coefficient H1 approximation.
5. Normal flux derivative from the original distribution equation, subtraction
   of known products and multiplication by the bounded C1 reciprocal.
6. Finite L2 norm bounds, complete Hessian, actual order-two array and norm.
7. Interior quotient construction in every coordinate and the same norm bound.

New modules (all root-reachable and audited):
- `BoundaryCoefficientEntries`
- `BoundaryCoefficientNorm`
- `BoundaryDerivativeData`
- `BoundaryDifferenceTest`
- `BoundaryDiscreteIdentity`
- `BoundaryEnergyFields`
- `BoundaryEnergyInequality`
- `BoundaryFluxDerivatives`
- `BoundaryFluxEquation`
- `BoundaryFluxProducts`
- `BoundaryH2Estimate`
- `BoundaryHessian`
- `BoundaryLocalizedIdentity`
- `BoundaryMixedPartials`
- `BoundaryNormalNorm`
- `BoundaryNormalRecovery`
- `BoundaryPDEData`
- `BoundarySecondArray`
- `BoundaryTangentialPartials`
- `BoundaryTestNorm`
- `BoundaryWeakEquation`
- `EllipticDifferenceAlgebra`
- `HalfSpaceCutoff`
- `HalfSpaceDifferenceBound`
- `HalfSpaceGeometry`
- `InteriorCoefficientNorm`
- `InteriorCutoff`
- `InteriorDifferenceTest`
- `InteriorDiscreteIdentity`
- `InteriorEnergyInequality`
- `InteriorGeometry`
- `InteriorH2Estimate`
- `InteriorHessian`
- `InteriorLocalizedIdentity`
- `InteriorPDEData`
- `InteriorSecondArray`
- `InteriorSecondPartials`
- `InteriorTestNorm`
- `InteriorVectorDifferenceBound`
- `InteriorWeakEquation`
- `InvariantDomainDifference`
- `L2EllipticEnergy`
- `L2RawEstimates`
- `L2RawFiniteSum`
- `L2RawPairingLimits`
- `L2RawRestriction`
- `L2RawSobolevNorm`
- `LocalCoefficientDifference`
- `LocalRawDifferenceBounds`
- `PositiveC1Reciprocal`
- `RawWeakDifference`
- `SecondWeakArray`
- `VectorRawDifferenceBound`
- `WeakDivergenceIsolation`
- `WeakPartialC1Multiplier`
- `WeakPartialC1Norm`
- `WeakPartialH1MultiplierTest`
- `WeakPartialLinear`
- `WeakPartialReverse`
- `WholeSpaceDifferenceBound`
