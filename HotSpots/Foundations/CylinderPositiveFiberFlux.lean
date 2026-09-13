import HotSpots.Foundations.CylinderMixedFiberGreen
import HotSpots.Foundations.CylinderTraceOrder

/-! Positive reflecting endpoint terms in the actual mixed fiber formula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev

theorem weighted_all_fiber_green {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B)) (u : graph W) :
    ∀ᵐ y ∂volume.restrict B, ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 A →
      (∫ x in Ioo 0 A, axial n (gradientMap W u (point n (x, y))) * ψ x) =
        weightedTrace hA ho hb hc hn W true u y * ψ A -
        weightedTrace hA ho hb hc hn W false u y * ψ 0 -
        ∫ x in Ioo 0 A, scalarMap W u (point n (x, y)) * deriv ψ x := by
  have hs := ae_section_eq_of_ae (W.ae_iff.mp (scalar_toBaseGraph_ae W u))
  have hg := ae_section_eq_of_ae (W.ae_iff.mp (gradient_toBaseGraph_ae W u))
  filter_upwards [trace_all_fiber_green hA ho hb hc hn (toBaseGraph W u), hs, hg] with y hy hsy hgy
  intro ψ hψ
  have hh := hy ψ hψ
  have he₁ : (∫ x in Ioo 0 A, axial n (Sobolev.gradientMap (domain A B) (toBaseGraph W u) (point n (x, y))) * ψ x) =
      ∫ x in Ioo 0 A, axial n (gradientMap W u (point n (x, y))) * ψ x := by
    apply integral_congr_ae
    exact hgy.mono fun x hx => congrArg (fun v : Space (n + 1) => axial n v * ψ x) hx
  have he₂ : (∫ x in Ioo 0 A, Sobolev.scalarMap (domain A B) (toBaseGraph W u) (point n (x, y)) * deriv ψ x) =
      ∫ x in Ioo 0 A, scalarMap W u (point n (x, y)) * deriv ψ x := by
    apply integral_congr_ae
    exact hsy.mono fun x hx => congrArg (fun v : ℝ => v * deriv ψ x) hx
  rw [he₁, he₂] at hh
  exact hh

theorem nonnegative_fiber_flux {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))
    (u : graph W) (hleft : weightedTrace hA ho hb hc hn W false u = 0)
    (hu : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W u z) :
    ∀ᵐ y ∂volume.restrict B, ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 A → 0 ≤ ψ A →
      -(∫ x in Ioo 0 A, scalarMap W u (point n (x, y)) * deriv ψ x) ≤
        ∫ x in Ioo 0 A, axial n (gradientMap W u (point n (x, y))) * ψ x := by
  have hl : ∀ᵐ y ∂volume.restrict B, weightedTrace hA ho hb hc hn W false u y = 0 := by
    rw [hleft]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict B)
  filter_upwards [weighted_all_fiber_green hA ho hb hc hn W u, hl,
    weightedTrace_nonnegative hA ho hb hc hn W true u hu] with y hy hly hry
  intro ψ hψ hright
  have hh := hy ψ hψ
  rw [hly, zero_mul, sub_zero] at hh
  linarith [mul_nonneg hry hright]

end HotSpots.Cylinder
