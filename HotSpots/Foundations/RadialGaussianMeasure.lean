import HotSpots.Definitions

/-! The actual finite radial Gaussian law on (0,R). Its density is allowed
to vanish at zero; no bounded positive weight on the closed interval is assumed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.RadialGaussian

def density (n : ℕ) (r : ℝ) : ℝ := r ^ (n - 1) * Real.exp (-(r ^ 2))

def mass (n : ℕ) (R : ℝ) : ℝ := ∫ r in Ioo 0 R, density n r

theorem density_continuous (n : ℕ) : Continuous (density n) := by
  unfold density
  fun_prop

theorem density_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < density n r :=
  mul_pos (pow_pos hr _) (Real.exp_pos _)

theorem density_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ density n r :=
  mul_nonneg (pow_nonneg hr _) (Real.exp_pos _).le

theorem density_integrable (n : ℕ) (R : ℝ) :
    Integrable (density n) (volume.restrict (Ioo 0 R)) :=
  (density_continuous n).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem mass_pos (n : ℕ) {R : ℝ} (hR : 0 < R) : 0 < mass n R := by
  have hi := intervalIntegral.integral_pos hR (density_continuous n).continuousOn
    (fun x hx => density_nonneg n hx.1.le)
    ⟨R, ⟨hR.le, le_rfl⟩, density_pos n hR⟩
  simpa only [mass, intervalIntegral.integral_of_le hR.le, restrict_Ioo_eq_restrict_Ioc] using hi

def normalizedDensity (n : ℕ) (R r : ℝ) : ℝ := (mass n R)⁻¹ * density n r

theorem normalizedDensity_continuous (n : ℕ) (R : ℝ) : Continuous (normalizedDensity n R) :=
  continuous_const.mul (density_continuous n)

theorem normalizedDensity_nonneg (n : ℕ) {R : ℝ} (hR : 0 < R) :
    0 ≤ᵐ[volume.restrict (Ioo 0 R)] normalizedDensity n R := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact mul_nonneg (inv_pos.mpr (mass_pos n hR)).le (density_nonneg n hr.1.le)

theorem normalizedDensity_integrable (n : ℕ) (R : ℝ) :
    Integrable (normalizedDensity n R) (volume.restrict (Ioo 0 R)) :=
  (density_integrable n R).const_mul _

theorem normalizedDensity_integral (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ r in Ioo 0 R, normalizedDensity n R r) = 1 := by
  unfold normalizedDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos n hR).ne'

def probability (n : ℕ) {R : ℝ} (_hR : 0 < R) : Measure ℝ :=
  (volume.restrict (Ioo 0 R)).withDensity (fun r => ENNReal.ofReal (normalizedDensity n R r))

instance probability_isProbability (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (probability n hR) where
  measure_univ := by
    rw [probability, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (normalizedDensity_integrable n R)
        (normalizedDensity_nonneg n hR), normalizedDensity_integral n hR, ENNReal.ofReal_one]

theorem probability_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {R : ℝ} (hR : 0 < R) (f : ℝ → E) :
    (∫ r, f r ∂probability n hR) = (mass n R)⁻¹ • ∫ r in Ioo 0 R, density n r • f r := by
  have hm := (normalizedDensity_integrable n R).aestronglyMeasurable.aemeasurable.real_toNNReal
  change (∫ r, f r ∂(volume.restrict (Ioo 0 R)).withDensity
    (fun r => (Real.toNNReal (normalizedDensity n R r) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul₀ hm, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [normalizedDensity_nonneg n hR] with r hr
  change (Real.toNNReal (normalizedDensity n R r) : ℝ) • f r = _
  rw [Real.coe_toNNReal _ hr]
  exact mul_smul _ _ _

end HotSpots.RadialGaussian
