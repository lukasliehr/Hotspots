import HotSpots.Heat.Comparison.ActualMixedDuhamel
import HotSpots.Heat.Semigroup.CylinderMixedHeatOrder

/-! The exact weak eigen-equation gives exponential rescaling of the actual mixed heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixedHeat_weak_eigen_rescaled (ev : ℝ) (u : mixedSpace hA ho hb hc hn W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = ev * inner ℝ (scalarMap W u.val) (scalarMap W v.val))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (ev * t) • mixedHeat hA ho hb hc hn W t.toNNReal (scalarMap W u.val) = scalarMap W u.val := by
  have hh := mixedHeat_stationary_duhamel hA ho hb hc hn W ev u 0
    (fun v => by simpa only [sub_zero, real_inner_smul_left] using hu v) ht
  simp only [map_zero, smul_zero, intervalIntegral.integral_zero] at hh
  exact sub_eq_zero.mp hh

end HotSpots.Cylinder
