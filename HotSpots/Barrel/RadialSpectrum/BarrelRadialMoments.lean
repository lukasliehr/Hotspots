import HotSpots.Barrel.RadialSpectrum.BarrelEnergy
import HotSpots.Gaussian.UniformBallPolar

/-! The actual uniform-ball radial probability and its exact first deficit moment. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

def beta (p : ℕ) : Measure ℝ := Polar.ballRadialProbability p 1

instance beta_isProbability (p : ℕ) [NeZero p] : IsProbabilityMeasure (beta p) :=
  Polar.ballRadialProbability_isProbability (Nat.pos_of_neZero p) (by norm_num)

theorem beta_density {p : ℕ} (hp : 0 < p) :
    beta p = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun s => ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))) := by
  simpa only [beta, one_pow, inv_one, mul_one] using
    Polar.ballRadial_density hp (by norm_num : (0 : ℝ) < 1)

theorem beta_density_closed {p : ℕ} (hp : 0 < p) :
    beta p = (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun s => ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))) := by
  rw [beta_density hp, restrict_Ioo_eq_restrict_Icc]

theorem beta_integral {p : ℕ} (hp : 0 < p) (f : ℝ → ℝ) :
    (∫ s, f s ∂beta p) = ∫ s in Ioo (0 : ℝ) 1, (p : ℝ) * s ^ (p - 1) * f s := by
  rw [beta_density hp, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change (ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))).toReal • f s = (p : ℝ) * s ^ (p - 1) * f s
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _)), smul_eq_mul]

theorem beta_integrable_iff {p : ℕ} (hp : 0 < p) (f : ℝ → ℝ) :
    Integrable f (beta p) ↔
      Integrable (fun s => (p : ℝ) * s ^ (p - 1) * f s) (volume.restrict (Ioo 0 1)) := by
  rw [beta_density hp, integrable_withDensity_iff_integrable_smul'
    (by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal ((p : ℝ) * s ^ (p - 1))))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _)), smul_eq_mul]

theorem beta_continuous_integrable {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : Integrable f (beta p) := by
  rw [beta_integrable_iff hp]
  exact (((continuous_const.mul (continuous_id.pow (p - 1))).continuousOn.mul hf).integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem beta_mass {p : ℕ} (hp : 0 < p) : (∫ _, (1 : ℝ) ∂beta p) = 1 := by
  let : NeZero p := ⟨hp.ne'⟩
  simp

theorem beta_first_moment {p : ℕ} (hp : 0 < p) : (∫ s, s ∂beta p) = (p : ℝ) / (p + 1) := by
  rw [beta_integral hp]
  have hfun : (fun s : ℝ => (p : ℝ) * s ^ (p - 1) * s) = fun s => (p : ℝ) * s ^ p := by
    funext s
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
  rw [hfun, integral_const_mul]
  have hpow : (∫ s in Ioo (0 : ℝ) 1, s ^ p) = 1 / ((p : ℝ) + 1) := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  rw [hpow]
  ring

theorem beta_deficit_moment {p : ℕ} (hp : 0 < p) :
    (∫ s, 1 - s ∂beta p) = 1 / ((p : ℝ) + 1) := by
  let : NeZero p := ⟨hp.ne'⟩
  have hi : Integrable (fun s : ℝ => s) (beta p) := beta_continuous_integrable hp continuousOn_id
  rw [integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun s : ℝ => s) (integrable_const _) hi,
    beta_mass hp, beta_first_moment hp]
  have h : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end HotSpots.Barrel
