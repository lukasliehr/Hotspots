import HotSpots.Core.SpectralGap.CoreMarginalConstants
import HotSpots.Core.SpectralGap.IntervalConditionalGap

/-! The actual anisotropic constants, their limits, and their common nonnegative eventual error. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.CoreVariance

def baseline : ℝ := 1 + Real.pi ^ 2 / 16
def axialGap (D : ℝ) (n : ℕ) : ℝ := Real.exp (-(D / (n : ℝ)) * 16) * baseline
def coupling (L : ℝ) (n : ℕ) : ℝ := L * ((n : ℝ)⁻¹ + (Real.sqrt (n : ℝ))⁻¹)
def axialConstant (D L : ℝ) (n : ℕ) : ℝ :=
  (axialGap D n)⁻¹ * (1 + CoreMarginal.constant L n * coupling L n)
def transverseConstant (L : ℝ) (n : ℕ) : ℝ :=
  CoreMarginal.constant L n * (1 + (Real.sqrt (n : ℝ))⁻¹)
def error (D L : ℝ) (n : ℕ) : ℝ :=
  max (axialConstant D L n - baseline⁻¹) (transverseConstant L n - (1 / 2 : ℝ))

theorem baseline_pos : 0 < baseline := by unfold baseline; positivity
theorem axialGap_pos (D : ℝ) (n : ℕ) : 0 < axialGap D n := mul_pos (Real.exp_pos _) baseline_pos
theorem coupling_nonneg {L : ℝ} (hL : 0 ≤ L) (n : ℕ) : 0 ≤ coupling L n := by unfold coupling; positivity

theorem axialGap_eq (D : ℝ) (n : ℕ) :
    axialGap D n = IntervalPerturbation.uniformGap 4 (D / (n : ℝ)) := by
  norm_num [axialGap, baseline, IntervalPerturbation.uniformGap]

theorem coupling_eq (L : ℝ) {n : ℕ} (hn : 0 < n) :
    coupling L n = (1 + Real.sqrt (n : ℝ)) * L / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.sqrt_pos.mpr hn'
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  unfold coupling
  field_simp
  nlinarith only [congrArg (fun t : ℝ => L * t) hs]

theorem inv_sqrt_tendsto : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem coupling_tendsto (L : ℝ) : Tendsto (coupling L) atTop (𝓝 0) := by
  unfold coupling
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  simpa only [coupling, zero_add, mul_zero] using (hi.add inv_sqrt_tendsto).const_mul L

theorem axialGap_tendsto (D : ℝ) : Tendsto (axialGap D) atTop (𝓝 baseline) := by
  have hi := tendsto_const_div_atTop_nhds_zero_nat D
  have ht : Tendsto (fun n : ℕ => -(D / (n : ℝ)) * 16) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using hi.neg.mul_const 16
  unfold axialGap
  simpa only [Function.comp_def, Real.exp_zero, one_mul] using
    ((Real.continuous_exp.tendsto 0).comp ht).mul_const baseline

theorem axialConstant_tendsto (D : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (axialConstant D L) atTop (𝓝 baseline⁻¹) := by
  have hc := (CoreMarginal.constant_tendsto hL).mul (coupling_tendsto L)
  have hh := ((axialGap_tendsto D).inv₀ baseline_pos.ne').mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add hc)
  unfold axialConstant
  simpa only [mul_zero, add_zero, mul_one] using hh

theorem transverseConstant_tendsto {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (transverseConstant L) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hh := (CoreMarginal.constant_tendsto hL).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add inv_sqrt_tendsto)
  unfold transverseConstant
  simpa only [add_zero, mul_one] using hh

theorem error_tendsto (D : ℝ) {L : ℝ} (hL : 0 ≤ L) : Tendsto (error D L) atTop (𝓝 0) := by
  have hh := ((axialConstant_tendsto D hL).sub_const baseline⁻¹).max
    ((transverseConstant_tendsto hL).sub_const (1 / 2 : ℝ))
  unfold error
  simpa only [sub_self, max_self] using hh

theorem axialGap_le {D : ℝ} (hD : 0 ≤ D) (n : ℕ) : axialGap D n ≤ baseline := by
  have he : Real.exp (-(D / (n : ℝ)) * 16) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hD (Nat.cast_nonneg n))) (by norm_num))
  exact (mul_le_mul_of_nonneg_right he baseline_pos.le).trans_eq (one_mul _)

theorem coefficient_errors_nonneg {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) {n : ℕ}
    (hn : 4 ≤ n) (hLn : L ≤ Real.sqrt (n : ℝ)) :
    0 ≤ axialConstant D L n - baseline⁻¹ ∧
      0 ≤ transverseConstant L n - (1 / 2 : ℝ) := by
  have hm := (CoreMarginal.constant_bounds hL hn hLn).1
  have hm0 : 0 ≤ CoreMarginal.constant L n := by linarith
  have hcouple := coupling_nonneg hL n
  have hinv : baseline⁻¹ ≤ (axialGap D n)⁻¹ :=
    (inv_le_inv₀ baseline_pos (axialGap_pos D n)).mpr (axialGap_le hD n)
  constructor
  · dsimp [axialConstant]
    nlinarith [mul_nonneg hm0 hcouple, inv_pos.mpr (axialGap_pos D n)]
  · dsimp [transverseConstant]
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ))]

theorem error_eventually_nonneg {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ error D L n := by
  filter_upwards [CoreMarginal.eventual_dimension_bounds L] with n hn
  exact ((coefficient_errors_nonneg hD hL hn.1 hn.2).1).trans (le_max_left _ _)

theorem axialConstant_le_error (D L : ℝ) (n : ℕ) : axialConstant D L n ≤ baseline⁻¹ + error D L n := by
  have hh := le_max_left (axialConstant D L n - baseline⁻¹) (transverseConstant L n - (1 / 2 : ℝ))
  change _ ≤ _ + max _ _
  linarith

theorem transverseConstant_le_error (D L : ℝ) (n : ℕ) :
    transverseConstant L n ≤ (1 / 2 : ℝ) + error D L n := by
  have hh := le_max_right (axialConstant D L n - baseline⁻¹) (transverseConstant L n - (1 / 2 : ℝ))
  change _ ≤ _ + max _ _
  linarith

end HotSpots.CoreVariance
