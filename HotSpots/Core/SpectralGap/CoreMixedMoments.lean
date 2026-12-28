import HotSpots.Core.SpectralGap.CoreMixedTest
import HotSpots.Core.Interval.IntervalProbabilityGround

/-! The actual interval quadratic moments used by the cylinder Rayleigh test. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.CoreMixed

def moment (A ε a : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 A, IntervalPerturbation.density a ε x * (f x) ^ 2

theorem moment_integrable {A : ℝ} (ε a : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 A)) :
    IntegrableOn (fun x => IntervalPerturbation.density a ε x * (f x) ^ 2) (Ioo 0 A) :=
  ((((IntervalPerturbation.density_smooth a ε).continuous.continuousOn).mul
    (hf.pow 2)).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem moment_nonneg (A ε a : ℝ) (f : ℝ → ℝ) : 0 ≤ moment A ε a f :=
  integral_nonneg fun x => mul_nonneg (IntervalPerturbation.density_pos a ε x).le (sq_nonneg _)

theorem density_le_baseline {ε a x : ℝ} (ha : 2 ≤ a) (hx : 0 ≤ x) :
    IntervalPerturbation.density a ε x ≤ IntervalPerturbation.density 2 ε x := by
  rw [density_ratio]
  have he : Real.exp (-(a - 2) * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr ha)) hx)
  exact mul_le_of_le_one_right (IntervalPerturbation.density_pos 2 ε x).le he

theorem moment_le_baseline {A ε a : ℝ} (ha : 2 ≤ a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 A)) : moment A ε a f ≤ moment A ε 2 f := by
  apply integral_mono_ae (moment_integrable ε a hf) (moment_integrable ε 2 hf)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_le_mul_of_nonneg_right (density_le_baseline ha hx.1.le) (sq_nonneg _)

theorem profile_moment_positive {A : ℝ} (hA : 0 < A) (ε : ℝ) :
    0 < moment A ε 2 (profile hA ε) := by
  apply Interval.continuous_weighted_square_pos hA
    (IntervalPerturbation.density_smooth 2 ε).continuous.continuousOn
    (fun _ _ => IntervalPerturbation.density_pos 2 ε _) (profile_smooth hA ε).continuousOn
  exact ⟨A, ⟨hA.le, le_rfl⟩, (profile_positive hA ε ⟨hA, le_rfl⟩).ne'⟩

theorem baseline_moment_energy {A : ℝ} (hA : 0 < A) (ε : ℝ) :
    moment A ε 2 (slope hA ε) = baseline hA ε * moment A ε 2 (profile hA ε) := by
  have h := (IntervalPerturbation.ground hA 2 ε).weak_equation _ _
    (IntervalPerturbation.ground hA 2 ε).weak_pair (IntervalPerturbation.ground_zeroLeft hA 2 ε)
  simpa only [moment, slope, profile, baseline, mul_assoc, ← sq] using h

end HotSpots.CoreMixed
