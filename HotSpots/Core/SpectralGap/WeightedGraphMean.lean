import HotSpots.Spectrum.Forms.WeightedEigenfunctionIdentities
import HotSpots.Sobolev.Cylinder.WeightedGraphIdentities
import HotSpots.Sobolev.Compactness.FiniteMean

/-! The actual mean functional on a finite weighted weak graph. Nonzero
Neumann eigenvalues give zero mean by the full constant test. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteMean

theorem center_eq_self_of_average_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) (hf : average μ f = 0) : center μ f = f := by
  change f - average μ f • oneL2 μ = f
  rw [hf, zero_smul, sub_zero]

end HotSpots.FiniteMean

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) [IsFiniteMeasure (volume.restrict K)]

def meanMap : graph W →L[ℝ] ℝ := (FiniteMean.average W.measure).comp (scalarMap W)

theorem meanMap_apply (u : graph W) : meanMap W u = FiniteMean.mean W.measure (scalarMap W u) :=
  FiniteMean.average_apply W.measure (scalarMap W u)

theorem meanMap_probability [IsProbabilityMeasure W.measure] (u : graph W) :
    meanMap W u = ∫ z, scalarMap W u z ∂W.measure := by
  rw [meanMap_apply, FiniteMean.mean]
  simp [Measure.real]

omit [IsFiniteMeasure (volume.restrict K)] in
theorem integral_scalar_fromBase (u : Sobolev.graph K) :
    (∫ z, scalarMap W (fromBaseGraph W u) z ∂W.measure) = ∫ z, Sobolev.scalarMap K u z ∂W.measure :=
  integral_congr_ae (scalar_fromBaseGraph_ae W u)

omit [IsFiniteMeasure (volume.restrict K)] in
theorem integral_scalar_toBase (u : graph W) :
    (∫ z, Sobolev.scalarMap K (toBaseGraph W u) z ∂W.measure) = ∫ z, scalarMap W u z ∂W.measure :=
  integral_congr_ae (scalar_toBaseGraph_ae W u)

theorem form_eigen_mean_zero {ν : ℝ} {u : graph W} (hν : ν ≠ 0) (hu : IsFormEigenfunction W ν u) :
    meanMap W u = 0 := by
  have hraw : Weighted.IsEigenfunction W ν (scalarMap W u) :=
    (isEigenfunction_iff W).mpr ⟨u, hu, EventuallyEq.rfl⟩
  rw [meanMap_apply, FiniteMean.mean, hraw.integral_eq_zero hν, mul_zero]

theorem center_scalar_of_mean_zero (u : graph W) (hu : meanMap W u = 0) :
    FiniteMean.center W.measure (scalarMap W u) = scalarMap W u :=
  FiniteMean.center_eq_self_of_average_zero W.measure (scalarMap W u) hu

end HotSpots.WeightedSobolev
