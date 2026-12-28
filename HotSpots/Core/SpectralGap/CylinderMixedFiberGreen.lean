import HotSpots.Spectrum.Forms.CylinderMixedSpace
import HotSpots.Sobolev.Cylinder.CylinderFiberGreen
import HotSpots.Sobolev.Calculus.WeightedTruncation

/-! All AC fiber tests for the actual weighted mixed space, with both endpoint terms discharged. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

theorem mixed_all_fiber_green {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (W : Weight (domain A B)) (u : mixedSpace hA ho hb hc hn W) :
    ∀ᵐ y ∂volume.restrict B, ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 A → ψ A = 0 →
      (∫ x in Ioo 0 A, axial n (gradientMap W u.val (point n (x, y))) * ψ x) =
        -(∫ x in Ioo 0 A, scalarMap W u.val (point n (x, y)) * deriv ψ x) := by
  let U := toBaseGraph W u.val
  have hs := ae_section_eq_of_ae (W.ae_iff.mp (scalar_toBaseGraph_ae W u.val))
  have hg := ae_section_eq_of_ae (W.ae_iff.mp (gradient_toBaseGraph_ae W u.val))
  have hl : ∀ᵐ y ∂volume.restrict B, trace hA ho hb hc hn false U y = 0 := by
    have hzero : trace hA ho hb hc hn false U = 0 := u.property
    rw [hzero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict B)
  filter_upwards [trace_all_fiber_green hA ho hb hc hn U, hs, hg, hl] with y hy hsy hgy hly
  intro ψ hψ hright
  have h := hy ψ hψ
  have hleftInt : (∫ x in Ioo 0 A,
      axial n (Sobolev.gradientMap (domain A B) U (point n (x, y))) * ψ x) =
      ∫ x in Ioo 0 A, axial n (gradientMap W u.val (point n (x, y))) * ψ x := by
    apply integral_congr_ae
    exact hgy.mono fun x hx => congrArg (fun v : Space (n + 1) => axial n v * ψ x) hx
  have hrightInt : (∫ x in Ioo 0 A,
      Sobolev.scalarMap (domain A B) U (point n (x, y)) * deriv ψ x) =
      ∫ x in Ioo 0 A, scalarMap W u.val (point n (x, y)) * deriv ψ x := by
    apply integral_congr_ae
    exact hsy.mono fun x hx => congrArg (fun v : ℝ => v * deriv ψ x) hx
  rw [hleftInt, hrightInt, hright, hly, mul_zero, zero_mul, sub_zero, zero_sub] at h
  exact h

end HotSpots.Cylinder
