import HotSpots.Core.SpectralGap.ConditionalPartition

/-! Normalized first and second moments of the actual finite kernel,
their bounds, and the negative variance derivative of the first moment. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open IntervalPerturbation

def mean (A ε a : ℝ) : ℝ := moment A ε 1 a / partition A ε a

def variance (A ε a : ℝ) : ℝ := moment A ε 2 a / partition A ε a - mean A ε a ^ 2

def rho (A ε a x : ℝ) : ℝ := density a ε x / partition A ε a

theorem moment_integrable (A ε a : ℝ) (k : ℕ) :
    IntegrableOn (fun x => x ^ k * density a ε x) (Ioo 0 A) :=
  ((continuous_id.pow k).mul (density_smooth a ε).continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem moment_nonneg (A ε a : ℝ) (k : ℕ) : 0 ≤ moment A ε k a := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg (pow_nonneg hx.1.le k) (density_pos a ε x).le

theorem moment_upper (A ε a : ℝ) (k : ℕ) :
    moment A ε k a ≤ A ^ k * partition A ε a := by
  rw [partition, ← integral_const_mul]
  apply integral_mono_ae (moment_integrable A ε a k)
    (((density_smooth a ε).continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le k) (density_pos a ε x).le

theorem mean_nonneg {A : ℝ} (hA : 0 < A) (ε a : ℝ) : 0 ≤ mean A ε a :=
  div_nonneg (moment_nonneg A ε a 1) (partition_pos hA ε a).le

theorem mean_le {A : ℝ} (hA : 0 < A) (ε a : ℝ) : mean A ε a ≤ A := by
  apply (div_le_iff₀ (partition_pos hA ε a)).mpr
  simpa only [pow_one] using moment_upper A ε a 1

theorem centered_moment (A ε a m : ℝ) :
    (∫ x in Ioo 0 A, (x - m) ^ 2 * density a ε x) =
      moment A ε 2 a - 2 * m * moment A ε 1 a + m ^ 2 * partition A ε a := by
  have hi : IntegrableOn (density a ε) (Ioo 0 A) :=
    (density_smooth a ε).continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc
    _ = ∫ x in Ioo 0 A, (x ^ 2 * density a ε x - (2 * m) * (x ^ 1 * density a ε x)) +
        m ^ 2 * density a ε x := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = _ := by
      rw [integral_add (μ := volume.restrict (Ioo 0 A)) (f := fun x => x ^ 2 * density a ε x - (2 * m) * (x ^ 1 * density a ε x))
        (g := fun x => m ^ 2 * density a ε x)
        ((moment_integrable A ε a 2).integrable.sub ((moment_integrable A ε a 1).integrable.const_mul (2 * m)))
        (hi.const_mul (m ^ 2)),
        integral_sub (μ := volume.restrict (Ioo 0 A)) (f := fun x => x ^ 2 * density a ε x)
          (g := fun x => (2 * m) * (x ^ 1 * density a ε x))
          (moment_integrable A ε a 2) ((moment_integrable A ε a 1).const_mul (2 * m)),
        integral_const_mul, integral_const_mul]
      rfl

theorem variance_eq_centered {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    variance A ε a = (∫ x in Ioo 0 A, (x - mean A ε a) ^ 2 * density a ε x) / partition A ε a := by
  rw [centered_moment]
  unfold variance mean
  field_simp [(partition_pos hA ε a).ne']
  ring

theorem variance_nonneg {A : ℝ} (hA : 0 < A) (ε a : ℝ) : 0 ≤ variance A ε a := by
  rw [variance_eq_centered hA]
  apply div_nonneg _ (partition_pos hA ε a).le
  exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (density_pos a ε x).le)

theorem variance_le {A : ℝ} (hA : 0 < A) (ε a : ℝ) : variance A ε a ≤ A ^ 2 := by
  have h := (div_le_iff₀ (partition_pos hA ε a)).mpr (moment_upper A ε a 2)
  exact (sub_le_self _ (sq_nonneg (mean A ε a))).trans h

theorem mean_hasDerivAt {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    HasDerivAt (mean A ε) (-variance A ε a) a := by
  have h := (moment_hasDerivAt A ε 1 a).div (partition_hasDerivAt A ε a) (partition_pos hA ε a).ne'
  convert! h using 1
  unfold variance mean
  norm_num
  field_simp [(partition_pos hA ε a).ne']
  ring

theorem log_partition_hasDerivAt {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    HasDerivAt (fun b => Real.log (partition A ε b)) (-mean A ε a) a := by
  convert! (partition_hasDerivAt A ε a).log (partition_pos hA ε a).ne' using 1
  simp [mean, neg_div]

theorem rho_hasDerivAt {A : ℝ} (hA : 0 < A) (ε a x : ℝ) :
    HasDerivAt (fun b => rho A ε b x) (-(x - mean A ε a) * rho A ε a x) a := by
  have h := (density_parameter_derivative ε x a).div (partition_hasDerivAt A ε a) (partition_pos hA ε a).ne'
  convert! h using 1
  unfold mean rho
  field_simp [(partition_pos hA ε a).ne']
  ring

theorem rho_pos {A : ℝ} (hA : 0 < A) (ε a x : ℝ) : 0 < rho A ε a x :=
  div_pos (density_pos a ε x) (partition_pos hA ε a)

theorem rho_integral {A : ℝ} (hA : 0 < A) (ε a : ℝ) : (∫ x in Ioo 0 A, rho A ε a x) = 1 := by
  unfold rho
  rw [integral_div]
  exact div_self (partition_pos hA ε a).ne'

theorem probabilityDensity_eq_rho {A : ℝ} (hA : 0 < A) (ε a x : ℝ) :
    probabilityDensity hA a ε x = rho A ε a x := by
  unfold probabilityDensity normalizingFactor rho
  rw [← partition_eq_mass hA]
  ring

end HotSpots.ConditionalKernel
