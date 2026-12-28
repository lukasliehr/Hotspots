import HotSpots.Sobolev.Approximation.SobolevConvergence

/-! The norm of a graph built from a raw weak pair is the sum of its two
component squared integrals. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Sobolev

theorem norm_toLp_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [BoundedWeight.l2_norm_sq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)

theorem norm_ofHasH1Gradient_sq {d : ℕ} {K : Set (Space d)}
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G) :
    ‖ofHasH1Gradient hf‖ ^ 2 = (∫ x in K, ‖f x‖ ^ 2) + (∫ x in K, ‖G x‖ ^ 2) := by
  change ‖WithLp.toLp 2 (hf.1.toLp f, hf.2.1.toLp G)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖hf.1.toLp f‖ ^ 2 + ‖hf.2.1.toLp G‖ ^ 2 = _
  rw [norm_toLp_sq, norm_toLp_sq]

end HotSpots.Sobolev
