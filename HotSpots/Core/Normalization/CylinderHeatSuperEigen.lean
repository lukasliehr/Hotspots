import HotSpots.Heat.Comparison.ActualMixedDuhamel
import HotSpots.Heat.Semigroup.CylinderMixedHeatOrder
import HotSpots.UpperBound.LpIntegralOrder

/-! A nonnegative elliptic residual gives the actual mixed heat supersolution bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixedHeat_superEigen_rescaled (ev : ℝ) (u : mixedSpace hA ho hb hc hn W) (R : ScalarL2 W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = inner ℝ (ev • scalarMap W u.val + R) (scalarMap W v.val))
    (hR : ∀ᵐ z ∂W.measure, 0 ≤ R z) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂W.measure, Real.exp (ev * t) * mixedHeat hA ho hb hc hn W t.toNNReal (scalarMap W u.val) z ≤
      scalarMap W u.val z := by
  let f := scalarMap W u.val
  have hh := mixedHeat_stationary_duhamel hA ho hb hc hn W ev u (-R)
    (fun v => by simpa only [sub_neg_eq_add] using hu v) ht
  simp only [map_neg, smul_neg, intervalIntegral.integral_neg] at hh
  have hh' := congrArg (fun q : ScalarL2 W => -q) hh
  simp only [neg_sub, neg_neg] at hh'
  have hi : ∀ᵐ z ∂W.measure, 0 ≤ (∫ r in (0 : ℝ)..t,
      Real.exp (ev * r) • mixedHeat hA ho hb hc hn W r.toNNReal R) z := by
    apply OrderL2.intervalIntegral_nonnegative ht
    intro r _
    filter_upwards [mixedHeat_nonnegative hA ho hb hc hn W r.toNNReal R hR,
      Lp.coeFn_smul (Real.exp (ev * r)) (mixedHeat hA ho hb hc hn W r.toNNReal R)] with z hz he
    rw [he, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le hz
  rw [← hh'] at hi
  filter_upwards [hi, Lp.coeFn_sub f (Real.exp (ev * t) • mixedHeat hA ho hb hc hn W t.toNNReal f),
    Lp.coeFn_smul (Real.exp (ev * t)) (mixedHeat hA ho hb hc hn W t.toNNReal f)] with z hz hsub hsm
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul] at hz
  exact sub_nonneg.mp hz

end HotSpots.Cylinder
