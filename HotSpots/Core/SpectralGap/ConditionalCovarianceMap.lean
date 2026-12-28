import HotSpots.Core.SpectralGap.ConditionalCovarianceLinearity

/-! The actual conditional covariance defines a bounded linear map from the
joint scalar L2 space to the marginal, with operator norm at most A. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]

def probabilityCovarianceLp (F : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    Lp ℝ 2 (marginalProbability hA hε ho a hc ha hR hn).measure :=
  (probability_fiberCovariance_memLp hA hε ho a hc ha hR hn (Lp.memLp F)).toLp (fiberCovariance A ε a F)

theorem probabilityCovarianceLp_ae (F : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityCovarianceLp hA hε ho a hc ha hR hn F =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      fiberCovariance A ε a F :=
  (probability_fiberCovariance_memLp hA hε ho a hc ha hR hn (Lp.memLp F)).coeFn_toLp

theorem probabilityCovarianceLp_add (F G : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityCovarianceLp hA hε ho a hc ha hR hn (F + G) =
      probabilityCovarianceLp hA hε ho a hc ha hR hn F + probabilityCovarianceLp hA hε ho a hc ha hR hn G := by
  have he := probability_fiberCovariance_congr hA hε ho a hc ha hR hn (Lp.coeFn_add F G)
  have hadd := probability_fiberCovariance_add hA hε ho a hc ha hR hn (Lp.memLp F) (Lp.memLp G)
  apply Lp.ext
  exact (probabilityCovarianceLp_ae hA hε ho a hc ha hR hn (F + G)).trans (he.trans (hadd.trans
    (((probabilityCovarianceLp_ae hA hε ho a hc ha hR hn F).add
      (probabilityCovarianceLp_ae hA hε ho a hc ha hR hn G)).symm.trans (Lp.coeFn_add _ _).symm)))

theorem probabilityCovarianceLp_smul (c : ℝ) (F : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityCovarianceLp hA hε ho a hc ha hR hn (c • F) = c • probabilityCovarianceLp hA hε ho a hc ha hR hn F := by
  have he := probability_fiberCovariance_congr hA hε ho a hc ha hR hn (Lp.coeFn_smul c F)
  apply Lp.ext
  filter_upwards [probabilityCovarianceLp_ae hA hε ho a hc ha hR hn (c • F), he,
    probabilityCovarianceLp_ae hA hε ho a hc ha hR hn F,
    Lp.coeFn_smul c (probabilityCovarianceLp hA hε ho a hc ha hR hn F)] with y hy heq hf hs
  rw [hy, heq, hs]
  change covariance A ε (a y) (fun x => c • F (Cylinder.point n (x, y))) =
    c • probabilityCovarianceLp hA hε ho a hc ha hR hn F y
  rw [covariance_smul, hf]
  rfl

theorem probabilityCovarianceLp_norm_le (F : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    ‖probabilityCovarianceLp hA hε ho a hc ha hR hn F‖ ≤ A * ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA.le (norm_nonneg _))).mp
  rw [mul_pow, BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  calc
    _ = ∫ y, ‖fiberCovariance A ε a F y‖ ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure :=
      integral_congr_ae ((probabilityCovarianceLp_ae hA hε ho a hc ha hR hn F).mono
        fun _ hy => congrArg (fun v => ‖v‖ ^ 2) hy)
    _ ≤ _ := probability_fiberCovariance_norm_sq_bound hA hε ho a hc ha hR hn (Lp.memLp F)

def probabilityCovarianceMap : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure →L[ℝ]
    Lp ℝ 2 (marginalProbability hA hε ho a hc ha hR hn).measure :=
  LinearMap.mkContinuous
    { toFun := probabilityCovarianceLp hA hε ho a hc ha hR hn
      map_add' := probabilityCovarianceLp_add hA hε ho a hc ha hR hn
      map_smul' := fun c F => by simpa using probabilityCovarianceLp_smul hA hε ho a hc ha hR hn c F }
    A (fun F => by
      change ‖probabilityCovarianceLp hA hε ho a hc ha hR hn F‖ ≤ A * ‖F‖
      exact probabilityCovarianceLp_norm_le hA hε ho a hc ha hR hn F)

theorem probabilityCovarianceMap_ae (F : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityCovarianceMap hA hε ho a hc ha hR hn F =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      fiberCovariance A ε a F := probabilityCovarianceLp_ae hA hε ho a hc ha hR hn F

theorem probabilityCovarianceMap_norm_le : ‖probabilityCovarianceMap hA hε ho a hc ha hR hn‖ ≤ A := by
  apply ContinuousLinearMap.opNorm_le_bound _ hA.le
  intro F
  change ‖probabilityCovarianceLp hA hε ho a hc ha hR hn F‖ ≤ A * ‖F‖
  exact probabilityCovarianceLp_norm_le hA hε ho a hc ha hR hn F

end HotSpots.ConditionalKernel
