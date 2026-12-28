import HotSpots.Core.Normalization.CylinderHeatEigenRescaled

/-! Domination of an eigenfunction by the evolved profile and evolved error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev

private theorem eigen_heat_algebra {u hu hp hg P G c la lb t : ℝ} (hc : 0 ≤ c)
    (he : Real.exp (la * t) * hu = u) (hdom : hu ≤ c * hp + hg)
    (hP : Real.exp (lb * t) * hp ≤ P) (hG : hg ≤ G) :
    u ≤ c * Real.exp ((la - lb) * t) * P + Real.exp (la * t) * G := by
  have hexp : Real.exp (la * t) = Real.exp ((la - lb) * t) * Real.exp (lb * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ := mul_le_mul_of_nonneg_left hP (mul_nonneg hc (Real.exp_pos ((la - lb) * t)).le)
  have h₂ := mul_le_mul_of_nonneg_left hG (Real.exp_pos (la * t)).le
  have hh := mul_le_mul_of_nonneg_left hdom (Real.exp_pos (la * t)).le
  rw [he] at hh
  have hp' : Real.exp (la * t) * (c * hp) ≤ c * Real.exp ((la - lb) * t) * P := by
    rw [hexp]
    nlinarith [h₁]
  nlinarith

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem eigen_profile_heat_bound (ev base c : ℝ) (hc0 : 0 ≤ c)
    (u v : mixedSpace hA ho hb hc hn W) (g : ScalarL2 W)
    (hu : ∀ w : mixedSpace hA ho hb hc hn W,
      energy W u.val w.val = ev * inner ℝ (scalarMap W u.val) (scalarMap W w.val))
    (hinit : ∀ᵐ z ∂W.measure, scalarMap W u.val z ≤ c * scalarMap W v.val z + g z)
    {t : ℝ} (ht : 0 ≤ t) (P G : Space (n + 1) → ℝ)
    (hP : ∀ᵐ z ∂W.measure, Real.exp (base * t) * mixedHeat hA ho hb hc hn W t.toNNReal (scalarMap W v.val) z ≤ P z)
    (hG : ∀ᵐ z ∂W.measure, mixedHeat hA ho hb hc hn W t.toNNReal g z ≤ G z) :
    ∀ᵐ z ∂W.measure, scalarMap W u.val z ≤ c * Real.exp ((ev - base) * t) * P z + Real.exp (ev * t) * G z := by
  let T := mixedHeat hA ho hb hc hn W t.toNNReal
  let U := scalarMap W u.val
  let V := scalarMap W v.val
  have hinput : ∀ᵐ z ∂W.measure, U z ≤ (c • V + g) z := by
    filter_upwards [hinit, Lp.coeFn_add (c • V) g, Lp.coeFn_smul c V] with z hz ha hs
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
    exact hz
  have hd := mixedHeat_order hA ho hb hc hn W t.toNNReal U (c • V + g) hinput
  have he := mixedHeat_weak_eigen_rescaled hA ho hb hc hn W ev u hu ht
  have heae := Lp.coeFn_smul (Real.exp (ev * t)) (T U)
  change Real.exp (ev * t) • T U = U at he
  rw [he] at heae
  change ∀ᵐ z ∂W.measure, T U z ≤ T (c • V + g) z at hd
  rw [map_add, map_smul] at hd
  filter_upwards [hd, heae, hP, hG, Lp.coeFn_add (c • T V) (T g), Lp.coeFn_smul c (T V)]
    with z hd he hp hg ha hs
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul] at hd
  exact eigen_heat_algebra hc0 he.symm hd hp hg

end HotSpots.Cylinder
