import HotSpots.Foundations.CylinderMixedWeightChange
import HotSpots.Foundations.WeightedEqualMeasure

/-! Exact weak eigenfunction transport for identical mixed measures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W V : Weight (domain A B))

theorem mixedValue_eq_of_density
    (he : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)] fun z => (V.density z : ℝ))
    (i : ℕ) : mixedValue hA ho hb hc hn W i = mixedValue hA ho hb hc hn V i := by
  have hh := mixed_weight_compare hA ho hb hc hn W V (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)
    (he.mono fun z hz => by simpa only [one_mul, hz] using (le_rfl : (V.density z : ℝ) ≤ (V.density z : ℝ)))
    (he.mono fun z hz => by simpa only [one_mul, hz] using (le_rfl : (V.density z : ℝ) ≤ (V.density z : ℝ))) i
  simpa only [div_self (by norm_num : (1 : ℝ) ≠ 0), one_mul] using le_antisymm hh.1 hh.2

theorem changeMixedWeight_weak_eigen (he : W.measure = V.measure) {ev : ℝ}
    (u : mixedSpace hA ho hb hc hn W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = ev * inner ℝ (scalarMap W u.val) (scalarMap W v.val)) :
    ∀ v : mixedSpace hA ho hb hc hn V,
      energy V (changeMixedWeight hA ho hb hc hn W V u).val v.val =
        ev * inner ℝ (scalarMap V (changeMixedWeight hA ho hb hc hn W V u).val) (scalarMap V v.val) := by
  intro v
  let T := changeMixedWeight hA ho hb hc hn W V
  let v₀ := T.symm v
  have hv : T v₀ = v := T.apply_symm_apply v
  have hh : energy V (T u).val (T v₀).val =
      ev * inner ℝ (scalarMap V (T u).val) (scalarMap V (T v₀).val) := by
    change energy V (changeWeight W V u.val) (changeWeight W V v₀.val) =
      ev * inner ℝ (scalarMap V (changeWeight W V u.val)) (scalarMap V (changeWeight W V v₀.val))
    rw [changeWeight_energy_of_measure_eq W V he, changeWeight_scalar, changeWeight_scalar,
      W.changeL2_inner_of_measure_eq V he]
    exact hu v₀
  exact hv ▸ hh

end HotSpots.Cylinder
