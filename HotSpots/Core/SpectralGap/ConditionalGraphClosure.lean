import HotSpots.Core.SpectralGap.ConditionalAmbientMap
import HotSpots.Core.SpectralGap.ConditionalSmoothMean
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! Smooth approximation and closedness place the actual conditional pair
in the marginal Sobolev graph for every source graph element. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConditionalKernel

open WeightedSobolev

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]
  (ha₁ : ContDiffOn ℝ 1 a B) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ C)

theorem conditionalAmbient_of_smooth_mem {F : Space (n + 1) → ℝ}
    (hF : ContDiff ℝ 1 F) (hw : HasH1Gradient (Cylinder.domain A B) F (gradient F)) :
    conditionalAmbient hA hε ho a hc ha hR hn ha₁ hC hg
      (ofHasH1Gradient (jointProbability hA hε ho a hc ha hR hn) hw).val ∈
        graph (marginalProbability hA hε ho a hc ha hR hn) := by
  let J := jointProbability hA hε ho a hc ha hR hn
  let M := marginalProbability hA hε ho a hc ha hR hn
  let u := ofHasH1Gradient J hw
  have hs := (conditionalScalar_ae hA hε ho a hc ha hR hn u.val).trans
    (probability_fiberAverage_congr hA hε ho a hc ha hR hn (scalar_ofHasH1Gradient J hw))
  have hv := (conditionalGradient_ae hA hε ho a hc ha hR hn ha₁ hC hg u.val).trans
    (meanGradient_congr hA hε ho a hc ha hR hn
      (scalar_ofHasH1Gradient J hw) (gradient_ofHasH1Gradient J hw))
  apply (mem_graph_iff M _).mpr
  exact (smoothMean_hasH1Gradient hA hε ho a hc ha hR hn ha₁ hg hF
    (J.memLp_iff.mpr hw.1) (J.memLp_iff.mpr hw.2.1)).congr
      (M.base_absolutelyContinuous.ae_eq hs).symm (M.base_absolutelyContinuous.ae_eq hv).symm

theorem conditionalAmbient_ofHasH1Gradient_mem (hb : Bornology.IsBounded B) (hconv : Convex ℝ B)
    {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hw : HasH1Gradient (Cylinder.domain A B) F G) :
    conditionalAmbient hA hε ho a hc ha hR hn ha₁ hC hg
      (ofHasH1Gradient (jointProbability hA hε ho a hc ha hR hn) hw).val ∈
        graph (marginalProbability hA hε ho a hc ha hR hn) := by
  let J := jointProbability hA hε ho a hc ha hR hn
  let M := marginalProbability hA hε ho a hc ha hR hn
  obtain ⟨f, hf, hsm, ht⟩ := exists_smooth_graph_approximation J (Cylinder.domain_open ho)
    (Cylinder.domain_bounded hb) (Cylinder.domain_convex hconv) (Cylinder.domain_nonempty hA hn) hw
  have hv := ((graph J).subtypeL.continuous.tendsto _).comp ht
  have hout := ((conditionalAmbient hA hε ho a hc ha hR hn ha₁ hC hg).continuous.tendsto _).comp hv
  apply (graph_isClosed M).mem_of_tendsto hout
  exact Eventually.of_forall fun i => conditionalAmbient_of_smooth_mem hA hε ho a hc ha hR hn ha₁ hC hg
    ((hsm i).1.of_le (by simp)) (hf i)

theorem conditionalAmbient_mem (hb : Bornology.IsBounded B) (hconv : Convex ℝ B)
    (u : graph (jointProbability hA hε ho a hc ha hR hn)) :
    conditionalAmbient hA hε ho a hc ha hR hn ha₁ hC hg u.val ∈
      graph (marginalProbability hA hε ho a hc ha hR hn) := by
  let J := jointProbability hA hε ho a hc ha hR hn
  have he : ofHasH1Gradient J (hasH1Gradient J u) = u :=
    scalarMap_injective J (Cylinder.domain_open ho)
      (Lp.ext (scalar_ofHasH1Gradient J (hasH1Gradient J u)))
  have h := conditionalAmbient_ofHasH1Gradient_mem hA hε ho a hc ha hR hn ha₁ hC hg hb hconv (hasH1Gradient J u)
  rwa [he] at h

end HotSpots.ConditionalKernel
