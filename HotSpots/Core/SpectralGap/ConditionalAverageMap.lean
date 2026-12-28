import HotSpots.Core.SpectralGap.ConditionalAverageLinearity

/-! The actual conditional integral defines a contraction between the joint
and marginal L2 spaces, for scalar and Hilbert-space-valued inputs. -/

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
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def probabilityAverageLp (F : Lp E 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    Lp E 2 (marginalProbability hA hε ho a hc ha hR hn).measure :=
  (probability_fiberAverage_memLp hA hε ho a hc ha hR hn (Lp.memLp F)).toLp (fiberAverage A ε a F)

theorem probabilityAverageLp_ae (F : Lp E 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityAverageLp hA hε ho a hc ha hR hn F =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      fiberAverage A ε a F :=
  (probability_fiberAverage_memLp hA hε ho a hc ha hR hn (Lp.memLp F)).coeFn_toLp

theorem probabilityAverageLp_add (F G : Lp E 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityAverageLp hA hε ho a hc ha hR hn (F + G) =
      probabilityAverageLp hA hε ho a hc ha hR hn F + probabilityAverageLp hA hε ho a hc ha hR hn G := by
  have he := probability_fiberAverage_congr hA hε ho a hc ha hR hn (Lp.coeFn_add F G)
  have hadd := probability_fiberAverage_add hA hε ho a hc ha hR hn (Lp.memLp F) (Lp.memLp G)
  apply Lp.ext
  exact (probabilityAverageLp_ae hA hε ho a hc ha hR hn (F + G)).trans (he.trans (hadd.trans
    (((probabilityAverageLp_ae hA hε ho a hc ha hR hn F).add
      (probabilityAverageLp_ae hA hε ho a hc ha hR hn G)).symm.trans (Lp.coeFn_add _ _).symm)))

theorem probabilityAverageLp_smul (c : ℝ) (F : Lp E 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityAverageLp hA hε ho a hc ha hR hn (c • F) = c • probabilityAverageLp hA hε ho a hc ha hR hn F := by
  have he := probability_fiberAverage_congr hA hε ho a hc ha hR hn (Lp.coeFn_smul c F)
  apply Lp.ext
  filter_upwards [probabilityAverageLp_ae hA hε ho a hc ha hR hn (c • F), he,
    probabilityAverageLp_ae hA hε ho a hc ha hR hn F,
    Lp.coeFn_smul c (probabilityAverageLp hA hε ho a hc ha hR hn F)] with y hy heq hf hs
  rw [hy, heq, hs]
  change average A ε (a y) (fun x => c • F (Cylinder.point n (x, y))) =
    c • probabilityAverageLp hA hε ho a hc ha hR hn F y
  rw [average_smul, hf]
  rfl

theorem probabilityAverageLp_norm_le (F : Lp E 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    ‖probabilityAverageLp hA hε ho a hc ha hR hn F‖ ≤ ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  calc
    _ = ∫ y, ‖fiberAverage A ε a F y‖ ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure :=
      integral_congr_ae ((probabilityAverageLp_ae hA hε ho a hc ha hR hn F).mono
        fun _ hy => congrArg (fun v => ‖v‖ ^ 2) hy)
    _ ≤ _ := probability_fiberAverage_norm_sq_bound hA hε ho a hc ha hR hn (Lp.memLp F)

def probabilityAverageMap : Lp E 2 (jointProbability hA hε ho a hc ha hR hn).measure →L[ℝ]
    Lp E 2 (marginalProbability hA hε ho a hc ha hR hn).measure :=
  LinearMap.mkContinuous
    { toFun := probabilityAverageLp hA hε ho a hc ha hR hn
      map_add' := probabilityAverageLp_add hA hε ho a hc ha hR hn
      map_smul' := fun c F => by simpa using probabilityAverageLp_smul hA hε ho a hc ha hR hn c F }
    1 (fun F => by
      change ‖probabilityAverageLp hA hε ho a hc ha hR hn F‖ ≤ 1 * ‖F‖
      rw [one_mul]
      exact probabilityAverageLp_norm_le hA hε ho a hc ha hR hn F)

theorem probabilityAverageMap_ae (F : Lp E 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    probabilityAverageMap hA hε ho a hc ha hR hn F =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      fiberAverage A ε a F := probabilityAverageLp_ae hA hε ho a hc ha hR hn F

theorem probabilityAverageMap_norm_le : ‖probabilityAverageMap hA hε ho a hc ha hR hn (E := E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  change ‖probabilityAverageLp hA hε ho a hc ha hR hn F‖ ≤ 1 * ‖F‖
  rw [one_mul]
  exact probabilityAverageLp_norm_le hA hε ho a hc ha hR hn F

end HotSpots.ConditionalKernel
