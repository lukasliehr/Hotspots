import HotSpots.Core.SpectralGap.ConditionalMoments

/-! Actual scalar and vector conditional integrals, together with the
centered form of the covariance term. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

theorem partition_continuous (A ε : ℝ) : Continuous (partition A ε) :=
  (show Differentiable ℝ (partition A ε) from fun a => (partition_hasDerivAt A ε a).differentiableAt).continuous

theorem mean_continuous {A : ℝ} (hA : 0 < A) (ε : ℝ) : Continuous (mean A ε) :=
  (show Differentiable ℝ (mean A ε) from fun a => (mean_hasDerivAt hA ε a).differentiableAt).continuous

theorem rho_joint_continuous {A : ℝ} (hA : 0 < A) (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => rho A ε p.1 p.2) := by
  unfold rho IntervalPerturbation.density
  apply Continuous.div
  · fun_prop
  · exact (partition_continuous A ε).comp continuous_fst
  · exact fun p => (partition_pos hA ε p.1).ne'

theorem rho_continuous {A : ℝ} (hA : 0 < A) (ε a : ℝ) : Continuous (rho A ε a) :=
  (rho_joint_continuous hA ε).comp (continuous_const.prodMk continuous_id)

def average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A ε a : ℝ) (f : ℝ → E) : E := ∫ x in Ioo 0 A, rho A ε a x • f x

def covariance (A ε a : ℝ) (f : ℝ → ℝ) : ℝ :=
  average A ε a (fun x => x * f x) - mean A ε a * average A ε a f

theorem average_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 A)) :
    IntegrableOn (fun x => rho A ε a x • f x) (Ioo 0 A) :=
  ((rho_continuous hA ε a).continuousOn.smul hf).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem average_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ} (hA : 0 < A) (ε a : ℝ) (c : E) : average A ε a (fun _ => c) = c := by
  unfold average
  rw [integral_smul_const, rho_integral hA, one_smul]

theorem covariance_eq_centered {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 A)) :
    covariance A ε a f = ∫ x in Ioo 0 A, (x - mean A ε a) * rho A ε a x * f x := by
  have hi : Integrable (fun x => rho A ε a x * f x) (volume.restrict (Ioo 0 A)) := by
    exact (average_integrable hA ε a hf).integrable
  have hxf : ContinuousOn (fun x => x * f x) (Icc 0 A) := by
    exact continuous_id.continuousOn.mul hf
  have hix : Integrable (fun x => rho A ε a x * (x * f x)) (volume.restrict (Ioo 0 A)) := by
    exact (average_integrable hA ε a hxf).integrable
  calc
    _ = (∫ x in Ioo 0 A, rho A ε a x * (x * f x)) -
        mean A ε a * (∫ x in Ioo 0 A, rho A ε a x * f x) := rfl
    _ = ∫ x in Ioo 0 A, rho A ε a x * (x * f x) - mean A ε a * (rho A ε a x * f x) := by
      rw [integral_sub (f := fun x => rho A ε a x * (x * f x))
        (g := fun x => mean A ε a * (rho A ε a x * f x)) hix (hi.const_mul (mean A ε a)), integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring

end HotSpots.ConditionalKernel
