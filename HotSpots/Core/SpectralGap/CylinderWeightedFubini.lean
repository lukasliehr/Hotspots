import HotSpots.Core.SpectralGap.MeasurableConditionalWeight

/-! Fubini for an actual cylinder weight with a proved real density representative. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}
  (W : WeightedSobolev.Weight (domain A B)) {w : Space (n + 1) → ℝ}
  (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)] w)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

include hw

theorem weighted_fiber_integrable {F : Space (n + 1) → E} (hF : Integrable F W.measure) :
    Integrable (fun p : ℝ × Space n => w (point n p) • F (point n p))
      ((volume.restrict (Ioo 0 A)).prod (volume.restrict B)) :=
  (point_restrict A B).integrable_comp_of_integrable ((W.integrable_real_density_iff hw F).mp hF)

theorem weighted_fubini {F : Space (n + 1) → E} (hF : Integrable F W.measure) :
    (∫ z, F z ∂W.measure) = ∫ y in B, ∫ x in Ioo 0 A, w (point n (x, y)) • F (point n (x, y)) := by
  calc
    _ = ∫ p, w (point n p) • F (point n p)
        ∂(volume.restrict (Ioo 0 A)).prod (volume.restrict B) :=
      (W.integral_real_density hw F).trans (integral_point A B _).symm
    _ = _ := integral_prod_symm _ (weighted_fiber_integrable W hw hF)

end HotSpots.Cylinder
