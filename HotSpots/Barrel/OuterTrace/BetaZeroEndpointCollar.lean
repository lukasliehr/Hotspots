import HotSpots.Barrel.OuterTrace.IntervalZeroEndpointCollar
import HotSpots.Barrel.RadialSpectrum.BarrelProfileSlab

/-! Fixed-p weighted collar control for zero radial endpoints. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel

def betaCollarLower (p : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((p : ℝ) * (1 / 2 : ℝ) ^ (p - 1))

theorem betaCollarLower_ne_zero {p : ℕ} (hp : 0 < p) :
    betaCollarLower p ≠ 0 := by
  apply (ENNReal.ofReal_pos.mpr ?_).ne'
  exact mul_pos (by exact_mod_cast hp) (pow_pos (by norm_num) _)

theorem beta_collar_upper {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) :
    (beta p).restrict (Ioo a 1) ≤
      ENNReal.ofReal (p : ℝ) • volume.restrict (Ioo a 1) := by
  rw [beta_restrict_density hp ha, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right (Nat.cast_nonneg p)
    (pow_le_one₀ (ha.trans hs.1.le) hs.2.le)

theorem beta_collar_lower {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : (1 / 2 : ℝ) ≤ a) :
    betaCollarLower p • volume.restrict (Ioo a 1) ≤
      (beta p).restrict (Ioo a 1) := by
  rw [beta_restrict_density hp (by linarith), ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (ha.trans hs.1.le) _)
    (Nat.cast_nonneg p)

theorem beta_collar_volume_dominated {p : ℕ} (hp : 0 < p)
    {a : ℝ} (ha : (1 / 2 : ℝ) ≤ a) :
    volume.restrict (Ioo a 1) ≤
      (betaCollarLower p)⁻¹ • (beta p).restrict (Ioo a 1) := by
  have h := smul_le_smul_left (betaCollarLower p)⁻¹ (beta_collar_lower hp ha)
  simpa only [smul_smul, ENNReal.inv_mul_cancel (betaCollarLower_ne_zero hp)
    ENNReal.ofReal_ne_top, one_smul] using h

def betaCollarFactor (p : ℕ) : ℝ :=
  (p : ℝ) * ((betaCollarLower p)⁻¹).toReal

theorem betaCollarFactor_nonneg (p : ℕ) : 0 ≤ betaCollarFactor p :=
  mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

theorem beta_zero_right_collar {p : ℕ} (hp : 0 < p)
    {a : ℝ} (ha : (1 / 2 : ℝ) ≤ a) (ha1 : a ≤ 1)
    {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a 1)
    (hg : MemLp g 2 ((beta p).restrict (Ioo a 1)))
    (hd : deriv f =ᵐ[volume.restrict (Ioo a 1)] g) (hz : f 1 = 0) :
    (∫ s in Ioo a 1, ‖f s‖ ^ 2 ∂beta p) ≤
      betaCollarFactor p * (1 - a) ^ 2 *
        ∫ s in Ioo a 1, ‖g s‖ ^ 2 ∂beta p := by
  have hc : (betaCollarLower p)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (betaCollarLower_ne_zero hp)
  have hgf : MemLp g 2 (volume.restrict (Ioo a 1)) :=
    (hg.smul_measure hc).mono_measure (beta_collar_volume_dominated hp ha)
  have hff : MemLp f 2 (volume.restrict (Ioo a 1)) :=
    RealLine.continuous_memLp_interval
      (by simpa only [uIcc_of_le ha1] using hf.continuousOn)
  have hupper : (∫ s in Ioo a 1, ‖f s‖ ^ 2 ∂beta p) ≤
      (p : ℝ) * ∫ s in Ioo a 1, ‖f s‖ ^ 2 := by
    have h := integral_mono_measure (beta_collar_upper hp (by linarith : 0 ≤ a))
      (Eventually.of_forall fun s => sq_nonneg ‖f s‖)
      ((hff.smul_measure ENNReal.ofReal_ne_top).norm.integrable_sq)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Nat.cast_nonneg p),
      smul_eq_mul] using h
  have hlower : (∫ s in Ioo a 1, ‖g s‖ ^ 2) ≤
      ((betaCollarLower p)⁻¹).toReal * ∫ s in Ioo a 1, ‖g s‖ ^ 2 ∂beta p := by
    have h := integral_mono_measure (beta_collar_volume_dominated hp ha)
      (Eventually.of_forall fun s => sq_nonneg ‖g s‖)
      ((hg.smul_measure hc).norm.integrable_sq)
    simpa only [integral_smul_measure, smul_eq_mul] using h
  have hcol := RealLine.ac_zero_right_collar ha1 hf hgf hd hz
  calc
    _ ≤ (p : ℝ) * ∫ s in Ioo a 1, ‖f s‖ ^ 2 := hupper
    _ ≤ (p : ℝ) * ((1 - a) ^ 2 * ∫ s in Ioo a 1, ‖g s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg p)
    _ ≤ (p : ℝ) * ((1 - a) ^ 2 *
        (((betaCollarLower p)⁻¹).toReal * ∫ s in Ioo a 1, ‖g s‖ ^ 2 ∂beta p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlower (sq_nonneg _)) (Nat.cast_nonneg p)
    _ = _ := by dsimp [betaCollarFactor]; ring

end HotSpots.Barrel
