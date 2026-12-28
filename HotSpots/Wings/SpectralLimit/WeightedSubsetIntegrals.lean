import HotSpots.Core.SpectralGap.WeightRealIntegral
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

theorem setIntegral_real_density {d : ℕ} {D U : Set (Space d)}
    (W : WeightedSobolev.Weight D) {w : Space d → ℝ}
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict D] w)
    (hU : MeasurableSet U) (hUD : U ⊆ D) (f : Space d → ℝ) :
    (∫ z in U, f z ∂W.measure) = ∫ z in U, w z * f z := by
  rw [← integral_indicator hU, W.integral_real_density hw]
  have heq : (fun z => w z • U.indicator f z) = U.indicator (fun z => w z * f z) := by
    funext z
    by_cases hz : z ∈ U <;> simp [hz]
  rw [heq, integral_indicator hU, Measure.restrict_restrict hU, inter_eq_left.mpr hUD]

end HotSpots.BoundedWeight
