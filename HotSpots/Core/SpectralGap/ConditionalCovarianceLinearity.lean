import HotSpots.Core.SpectralGap.ConditionalCovarianceL2

/-! Linearity and representative independence of the actual conditional
covariance, with its L2 operator bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

theorem coordinate_mul_memLp {A : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) :
    MemLp (fun x => x * f x) 2 (volume.restrict (Ioo 0 A)) := by
  apply L2Composition.bounded_smul_memLp (C := A) continuous_id.aestronglyMeasurable hf
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2.le

theorem covariance_congr (A ε a : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioo 0 A)] g) :
    covariance A ε a f = covariance A ε a g := by
  have hx := average_congr A ε a (h.mono fun x hx => congrArg (fun t => x * t) hx)
  rw [covariance, covariance, hx, average_congr A ε a h]

theorem covariance_add {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) (hg : MemLp g 2 (volume.restrict (Ioo 0 A))) :
    covariance A ε a (fun x => f x + g x) = covariance A ε a f + covariance A ε a g := by
  have he : (fun x => x * (f x + g x)) = (fun x => x * f x + x * g x) := by
    funext x
    ring
  simp only [covariance, he, average_add hA ε a (coordinate_mul_memLp hf) (coordinate_mul_memLp hg),
    average_add hA ε a hf hg]
  ring

theorem covariance_smul (A ε a c : ℝ) (f : ℝ → ℝ) :
    covariance A ε a (fun x => c • f x) = c • covariance A ε a f := by
  have he : (fun x => x * (c • f x)) = (fun x => c • (x * f x)) := by
    funext x
    simp only [smul_eq_mul]
    ring
  unfold covariance
  rw [he, average_smul, average_smul]
  simp only [smul_eq_mul]
  ring

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]

theorem probability_fiberCovariance_congr {F G : Space (n + 1) → ℝ}
    (h : F =ᵐ[(jointProbability hA hε ho a hc ha hR hn).measure] G) :
    fiberCovariance A ε a F =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure] fiberCovariance A ε a G := by
  apply (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [Cylinder.weighted_ae_sections (jointProbability hA hε ho a hc ha hR hn) h] with y hy
  exact covariance_congr A ε (a y) hy

theorem probability_fiberCovariance_add {F G : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure)
    (hG : MemLp G 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    fiberCovariance A ε a (fun z => F z + G z) =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      (fun y => fiberCovariance A ε a F y + fiberCovariance A ε a G y) := by
  apply (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [Cylinder.weighted_memLp_sections (jointProbability hA hε ho a hc ha hR hn) hF,
    Cylinder.weighted_memLp_sections (jointProbability hA hε ho a hc ha hR hn) hG] with y hFy hGy
  exact covariance_add hA ε (a y) hFy hGy

theorem probability_fiberCovariance_norm_sq_bound {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    (∫ y, ‖fiberCovariance A ε a F y‖ ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure) ≤
      A ^ 2 * ∫ z, ‖F z‖ ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure := by
  simp only [Real.norm_eq_abs, sq_abs]
  apply (probability_integral_fiberCovariance_sq_le hA hε ho a hc ha hR hn hF).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
  rw [probability_integral_conditionalVariance hA hε ho a hc ha hR hn hF]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

end HotSpots.ConditionalKernel
