import HotSpots.Wings.BoundaryHeat.WingHeatRates
import HotSpots.Wings.BoundaryHeat.WingClippedCoreProfile

/-! Select the transverse dimension and then a fixed admissible wing length from strict limiting inequalities. -/
noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology
namespace HotSpots.Wing

theorem finite_dimension_selection {lam e : ℕ → ℝ} {lam0 T δ r ε : ℝ}
    (hlam : Tendsto lam atTop (𝓝 lam0)) (he : Tendsto e atTop (𝓝 0))
    (hε : 0 < ε) (hsep : 2 * lam0 * T < 1)
    (hcold : Real.exp (lam0 * T) * (1 / 10) < 1)
    (hhot : r < Real.exp (lam0 * (T - δ))) :
    ∀ᶠ n : ℕ in atTop,
      |lam n - lam0| < ε ∧ 2 * lam n * T < 1 ∧
      Real.exp (lam n * T) * (1 / 10 + e n) < 1 ∧
      r < Real.exp (lam n * (T - δ)) * (1 - e n) := by
  have hdist : Tendsto (fun n => |lam n - lam0|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hlam.sub_const lam0).abs
  have hs := (hlam.const_mul 2).mul_const T
  have hexp := (Real.continuous_exp.tendsto (lam0 * T)).comp (hlam.mul_const T)
  have hc := hexp.mul (he.const_add (1 / 10))
  simp only [add_zero] at hc
  have hexp' := (Real.continuous_exp.tendsto (lam0 * (T - δ))).comp (hlam.mul_const (T - δ))
  have hh := hexp'.mul (he.const_sub 1)
  simp only [sub_zero, mul_one] at hh
  filter_upwards [hdist.eventually (gt_mem_nhds hε), hs.eventually (gt_mem_nhds hsep),
    hc.eventually (gt_mem_nhds hcold), hh.eventually (lt_mem_nhds hhot)] with n h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem eventual_admissible_length (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ m : ℝ in atTop, 1 ≤ m ∧
      (∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) ∧
      4 * c * (2 * Real.sqrt n) ^ 2 ≤ m ^ 2 := by
  obtain ⟨m0, hm0, hM0⟩ := exists_length (n := n) hc
  filter_upwards [eventually_ge_atTop (max m0 (max 1 (4 * c * (2 * Real.sqrt n) ^ 2)))] with m hm
  have h0 : m0 ≤ m := (le_max_left _ _).trans hm
  have h1 : 1 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hA : 4 * c * (2 * Real.sqrt n) ^ 2 ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  refine ⟨h1, ?_, ?_⟩
  · intro y hy
    exact (hM0 y hy).trans ((sq_le_sq₀ hm0.le (zero_le_one.trans h1)).mpr h0)
  · nlinarith

theorem finite_length_selection (n : ℕ) {c Q T δ lam e r : ℝ}
    (hc : 0 ≤ c)
    (hcold : Real.exp (lam * T) * (1 / 10 + e) < 1)
    (hhot : r < Real.exp (lam * (T - δ)) * (1 - e)) :
    ∀ᶠ m : ℝ in atTop, 1 ≤ m ∧
      (∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) ∧
      4 * c * (2 * Real.sqrt n) ^ 2 ≤ m ^ 2 ∧
      Real.exp (lam * T) * (1 / 10 + e + heatError n c Q T m) < 1 ∧
      r < Real.exp (lam * (T - δ)) *
        (1 - e - (clippingError n c Q m + (4 * Q * c * (2 * Real.sqrt n) + 16 * ((n : ℝ) + 1) * T) / m)) := by
  have hco := ((heatError_tendsto n c Q T).const_add (1 / 10 + e)).const_mul (Real.exp (lam * T))
  simp only [add_zero] at hco
  have hh := ((interior_error_tendsto n c Q T).const_sub (1 - e)).const_mul (Real.exp (lam * (T - δ)))
  simp only [sub_zero] at hh
  filter_upwards [eventual_admissible_length n hc, hco.eventually (gt_mem_nhds hcold),
    hh.eventually (lt_mem_nhds hhot)] with m hm hco hh
  exact ⟨hm.1, hm.2.1, hm.2.2, hco, hh⟩

end HotSpots.Wing
