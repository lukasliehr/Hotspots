import HotSpots.Core.ProductMixing.ProductProjectionExplicit
import HotSpots.Core.SpectralGap.CoreVarianceConstants

/-! Explicit vanishing rates at the logarithmic heat time used in core normalization. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace HotSpots.CoreNormalization

def heatTime (n : ℕ) : ℝ := 2 * Real.log (n : ℝ)

theorem heatTime_tendsto : Tendsto heatTime atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)

def mixingRate (K L C c : ℝ) (n : ℕ) : ℝ :=
  C * Real.exp (-c * n) + 4 * L * Real.sqrt n * Real.exp (-2 * heatTime n) +
    2 * (K / Real.sqrt n) * L

theorem mixingRate_nonneg {K L C c : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C) (n : ℕ) :
    0 ≤ mixingRate K L C c n := by unfold mixingRate; positivity

theorem mixingRate_tendsto (K L C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (mixingRate K L C c) atTop (𝓝 0) := by
  have hmix : Tendsto (fun n : ℕ => Real.sqrt n * Real.exp (-2 * heatTime n)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * 2)) atTop (𝓝 0) := by
      simpa only [neg_sub, neg_neg, Function.comp_def] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 * 2 - 1 / 2)).comp tendsto_natCast_atTop_atTop
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (ProductProjection.transverse_time_substitution (K := 2) hn).symm
  have hmix' := hmix.const_mul (4 * L)
  have hinv : Tendsto (fun n : ℕ => 2 * (K / Real.sqrt n) * L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      (CoreVariance.inv_sqrt_tendsto.const_mul K).const_mul 2 |>.mul_const L
  change Tendsto (fun n => mixingRate K L C c n) atTop (𝓝 0)
  simpa only [mixingRate, mul_assoc, add_zero, zero_add, mul_zero] using
    ((CoreMass.exponential_tendsto C hc).add hmix').add hinv

theorem reactionFactor_tendsto {δ : ℕ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hδ : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ C * Real.exp (-c * n)) :
    Tendsto (fun n => Real.exp (δ n * heatTime n)) atTop (𝓝 1) :=
  Real.tendsto_exp_nhds_zero_nhds_one.comp
    (ProductProjection.reaction_timescale_tendsto hc (by norm_num : (0 : ℝ) < 2) hδ)

def heatError (δ : ℕ → ℝ) (K L C c S : ℝ) (n : ℕ) : ℝ :=
  2 * (Real.exp (δ n * heatTime n) - 1) + S * Real.exp (δ n * heatTime n) * mixingRate K L C c n

theorem heatError_tendsto {δ : ℕ → ℝ} {Cδ cδ c : ℝ} (hcδ : 0 < cδ) (hc : 0 < c)
    (hδ : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ Cδ * Real.exp (-cδ * n)) (K L C S : ℝ) :
    Tendsto (heatError δ K L C c S) atTop (𝓝 0) := by
  have he := reactionFactor_tendsto hcδ hδ
  change Tendsto (fun n => heatError δ K L C c S n) atTop (𝓝 0)
  simpa only [heatError, sub_self, mul_zero, add_zero] using
    ((he.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2).add
      ((he.const_mul S).mul (mixingRate_tendsto K L C hc))

end HotSpots.CoreNormalization
