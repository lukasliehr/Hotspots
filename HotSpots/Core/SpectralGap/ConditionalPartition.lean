import HotSpots.Core.SpectralGap.CompactParameterIntegral
import HotSpots.Core.Interval.IntervalProbabilityGround

/-! The actual finite exponential-quadratic partition integral and all
polynomial moments. Differentiation is justified by a compact dominator. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open IntervalPerturbation

def moment (A ε : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  ∫ x in Ioo 0 A, x ^ k * density a ε x

def partition (A ε a : ℝ) : ℝ := ∫ x in Ioo 0 A, density a ε x

theorem moment_zero (A ε a : ℝ) : moment A ε 0 a = partition A ε a := by
  simp [moment, partition]

theorem density_parameter_derivative (ε x a : ℝ) :
    HasDerivAt (fun b => density b ε x) (-x * density a ε x) a := by
  convert! (((hasDerivAt_id a).neg.mul_const x).sub_const (ε * x ^ 2)).exp using 1
  simp [density]
  ring

theorem moment_hasDerivAt (A ε : ℝ) (k : ℕ) (a : ℝ) :
    HasDerivAt (moment A ε k) (-moment A ε (k + 1) a) a := by
  have h := compactParameterIntegral_hasDerivAt
    (F := fun b x => x ^ k * density b ε x)
    (F' := fun b x => x ^ k * (-x * density b ε x))
    (by unfold Function.uncurry density; fun_prop)
    (by unfold Function.uncurry density; fun_prop)
    (fun b x => (density_parameter_derivative ε x b).const_mul (x ^ k)) A a
  convert! h using 1
  unfold moment
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [pow_succ]
  ring

theorem partition_hasDerivAt (A ε a : ℝ) :
    HasDerivAt (partition A ε) (-moment A ε 1 a) a := by
  have he : moment A ε 0 = partition A ε := funext (moment_zero A ε)
  rw [← he]
  exact moment_hasDerivAt A ε 0 a

theorem partition_eq_mass {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    partition A ε a = (boundedDensity hA a ε).measure.real univ := by
  have h := boundedDensity_integral_ambient hA a ε (fun _ => (1 : ℝ))
  simpa only [partition, mul_one, integral_const, smul_eq_mul, mul_one] using h.symm

theorem partition_pos {A : ℝ} (hA : 0 < A) (ε a : ℝ) : 0 < partition A ε a := by
  rw [partition_eq_mass hA]
  exact (boundedDensity hA a ε).mass_real_pos (domain_measure_ne_zero hA)

theorem partition_upper {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    partition A ε a ≤ A := by
  rw [partition_eq_mass hA]
  exact boundedDensity_mass_le hA ha hε

theorem partition_lower {A a b ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hab : a ≤ b) (hε : 0 ≤ ε) :
    A * Real.exp (-b * A - ε * A ^ 2) ≤ partition A ε a := by
  have hi : IntegrableOn (density a ε) (Ioo 0 A) :=
    (density_smooth a ε).continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc
    _ = ∫ _x in Ioo 0 A, Real.exp (-b * A - ε * A ^ 2) := by
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hA.le]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      apply le_trans _ (density_lower ha ⟨hε, le_rfl⟩ (Ioo_subset_Icc_self hx))
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hab hA.le]

end HotSpots.ConditionalKernel
