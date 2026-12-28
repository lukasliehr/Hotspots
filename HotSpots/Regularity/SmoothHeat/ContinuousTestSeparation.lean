import HotSpots.Regularity.DifferenceQuotients.WeakTestDerivatives

/-! Vanishing against every actual compact smooth test forces a continuous
L2 function to vanish pointwise on the open domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ}

theorem continuous_zero_of_test_integrals (hD : IsOpen D)
    (hf : MemLp f 2 (volume.restrict D)) (hc : ContinuousOn f D)
    (h : ∀ φ : Sobolev.Test D, (∫ x in D, f x * φ x) = 0) :
    EqOn f (fun _ => 0) D := by
  have he : f =ᵐ[volume.restrict D] (fun _ => 0) :=
    WeakPartial.ae_eq_of_test_integrals hD hf (MemLp.zero) (by
      intro φ
      simpa only [zero_mul, integral_zero] using h φ)
  exact Measure.eqOn_open_of_ae_eq he hD hc continuousOn_const

end HotSpots
