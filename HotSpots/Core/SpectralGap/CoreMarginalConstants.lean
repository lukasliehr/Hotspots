import HotSpots.Core.SpectralGap.GaussianBallGap

/-! The explicit marginal constants, including quantitative bounds and the dimension limit. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.CoreMarginal

def loss (L : ℝ) (n : ℕ) : ℝ :=
  GaussianBall.gapConstant n * L / (4 * (n : ℝ)) * (2 + Real.sqrt (n : ℝ))

def denominator (L : ℝ) (n : ℕ) : ℝ := 1 - loss L n

def constant (L : ℝ) (n : ℕ) : ℝ :=
  GaussianBall.gapConstant n * (1 + (Real.sqrt (n : ℝ))⁻¹) / denominator L n

theorem gaussian_constant_le_one {n : ℕ} (hn : 2 ≤ n) : GaussianBall.gapConstant n ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold GaussianBall.gapConstant
  apply (div_le_iff₀ (by linarith : 0 < 2 * ((n : ℝ) - 1))).mpr
  linarith

theorem gaussian_constant_error {n : ℕ} (hn : 2 ≤ n) :
    GaussianBall.gapConstant n - (1 / 2 : ℝ) ≤ (n : ℝ)⁻¹ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [GaussianBall.gapConstant_eq hn, add_sub_cancel_left]
  exact (inv_le_inv₀ (by linarith : 0 < 2 * ((n : ℝ) - 1)) (by linarith : 0 < (n : ℝ))).mpr (by linarith)

theorem sqrt_ge_two {n : ℕ} (hn : 4 ≤ n) : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]

theorem loss_bounds {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 4 ≤ n) :
    0 ≤ loss L n ∧ loss L n ≤ L / (2 * Real.sqrt (n : ℝ)) := by
  have hr := sqrt_ge_two hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := GaussianBall.gapConstant_ge_half (show 2 ≤ n by omega)
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  constructor
  · unfold loss
    positivity
  · calc
      loss L n ≤ L * ((2 + Real.sqrt (n : ℝ)) / (4 * (n : ℝ))) := by
        have hh := mul_le_mul_of_nonneg_right (gaussian_constant_le_one (show 2 ≤ n by omega))
          (show 0 ≤ L / (4 * (n : ℝ)) * (2 + Real.sqrt (n : ℝ)) by positivity)
        calc
          _ = GaussianBall.gapConstant n * (L / (4 * (n : ℝ)) * (2 + Real.sqrt (n : ℝ))) := by
            unfold loss
            ring
          _ ≤ _ := hh
          _ = _ := by ring
      _ ≤ L * (2 * Real.sqrt (n : ℝ))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hL
        rw [← one_div]
        apply (div_le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ)) (by positivity : 0 < 2 * Real.sqrt (n : ℝ))).mpr
        nlinarith
      _ = _ := div_eq_mul_inv _ _ |>.symm

theorem denominator_bounds {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 4 ≤ n)
    (hLn : L ≤ Real.sqrt (n : ℝ)) : (1 / 2 : ℝ) ≤ denominator L n ∧ denominator L n ≤ 1 := by
  obtain ⟨ht0, ht⟩ := loss_bounds hL hn
  have hr := sqrt_ge_two hn
  have hh : L / (2 * Real.sqrt (n : ℝ)) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (n : ℝ))).mpr
    linarith
  dsimp [denominator]
  constructor <;> linarith

theorem constant_bounds {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 4 ≤ n)
    (hLn : L ≤ Real.sqrt (n : ℝ)) : (1 / 2 : ℝ) ≤ constant L n ∧ constant L n ≤ 3 := by
  obtain ⟨hd, hd1⟩ := denominator_bounds hL hn hLn
  have hd0 : 0 < denominator L n := by linarith
  have hr := sqrt_ge_two hn
  have hs0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hs : (Real.sqrt (n : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ (by positivity : 0 < Real.sqrt (n : ℝ))).mpr (by linarith)
  have hc := GaussianBall.gapConstant_ge_half (show 2 ≤ n by omega)
  have hc1 := gaussian_constant_le_one (show 2 ≤ n by omega)
  dsimp [constant]
  constructor
  · apply (le_div_iff₀ hd0).mpr
    nlinarith
  · apply (div_le_iff₀ hd0).mpr
    nlinarith

theorem constant_error {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 4 ≤ n)
    (hLn : L ≤ Real.sqrt (n : ℝ)) :
    0 ≤ constant L n - (1 / 2 : ℝ) ∧
      constant L n - (1 / 2 : ℝ) ≤ (3 + L) / Real.sqrt (n : ℝ) := by
  have hb := constant_bounds hL hn hLn
  refine ⟨by linarith [hb.1], ?_⟩
  obtain ⟨hd, hd1⟩ := denominator_bounds hL hn hLn
  have hd0 : 0 < denominator L n := by linarith
  obtain ⟨ht0, ht⟩ := loss_bounds hL hn
  have hc0 : 0 ≤ GaussianBall.gapConstant n := le_trans (by norm_num) (GaussianBall.gapConstant_ge_half (by omega))
  have hc1 := gaussian_constant_le_one (show 2 ≤ n by omega)
  have hr := sqrt_ge_two hn
  have hs0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hdiff : constant L n - GaussianBall.gapConstant n ≤ 2 * ((Real.sqrt (n : ℝ))⁻¹ + loss L n) := by
    rw [constant, div_sub' hd0.ne']
    apply (div_le_iff₀ hd0).mpr
    have he : denominator L n = 1 - loss L n := rfl
    nlinarith [mul_le_mul_of_nonneg_right hc1 (add_nonneg hs0 ht0)]
  have hnr : (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    apply (inv_le_inv₀ (by positivity : 0 < (n : ℝ)) (by positivity : 0 < Real.sqrt (n : ℝ))).mpr
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  have he := gaussian_constant_error (show 2 ≤ n by omega)
  calc
    _ ≤ (n : ℝ)⁻¹ + 2 * ((Real.sqrt (n : ℝ))⁻¹ + loss L n) := by linarith
    _ ≤ (Real.sqrt (n : ℝ))⁻¹ + 2 * ((Real.sqrt (n : ℝ))⁻¹ + L / (2 * Real.sqrt (n : ℝ))) := by linarith
    _ = _ := by ring

theorem eventual_dimension_bounds (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ L ≤ Real.sqrt (n : ℝ) := by
  have hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact (eventually_ge_atTop 4).and (hr.eventually (eventually_ge_atTop L))

theorem denominator_eventually_pos {L : ℝ} (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, 0 < denominator L n := by
  filter_upwards [eventual_dimension_bounds L] with n hn
  exact lt_of_lt_of_le (by norm_num) (denominator_bounds hL hn.1 hn.2).1

theorem constant_tendsto {L : ℝ} (hL : 0 ≤ L) : Tendsto (constant L) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have herr : Tendsto (fun n => constant L n - (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => (3 + L) * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hi.const_mul (3 + L)
    apply squeeze_zero' _ _ hupper
    · filter_upwards [eventual_dimension_bounds L] with n hn
      exact (constant_error hL hn.1 hn.2).1
    · filter_upwards [eventual_dimension_bounds L] with n hn
      simpa only [div_eq_mul_inv] using (constant_error hL hn.1 hn.2).2
  simpa only [sub_add_cancel, zero_add] using herr.add_const (1 / 2 : ℝ)

end HotSpots.CoreMarginal
