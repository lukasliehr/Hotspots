import HotSpots.Core.SpectralGap.ConditionalGraphClosure
import HotSpots.Core.SpectralGap.ConditionalGradientEnergy

/-! The actual conditional mean is a bounded map of the weighted Sobolev
graphs, with the original weak-gradient formula and stated energy bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open WeightedSobolev

theorem marginalDensity_eq_exp_neg_potential {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
    (a : Space n → ℝ) (y : Space n) :
    marginalDensity A ε a y = Real.exp (-marginalPotential A ε a y) := by
  unfold marginalDensity gaussianFactor marginalPotential
  rw [neg_sub, Real.exp_sub, Real.exp_log (partition_pos hA ε (a y)), Real.exp_neg]
  ring

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]
  (ha₁ : ContDiffOn ℝ 1 a B) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ C)
  (hb : Bornology.IsBounded B) (hconv : Convex ℝ B)

def conditionalMeanMap : graph (jointProbability hA hε ho a hc ha hR hn) →L[ℝ]
    graph (marginalProbability hA hε ho a hc ha hR hn) :=
  ((conditionalAmbient hA hε ho a hc ha hR hn ha₁ hC hg).comp
    (graph (jointProbability hA hε ho a hc ha hR hn)).subtypeL).codRestrict _
      (conditionalAmbient_mem hA hε ho a hc ha hR hn ha₁ hC hg hb hconv)

theorem conditionalMeanMap_scalar (u : graph (jointProbability hA hε ho a hc ha hR hn)) :
    scalarMap (marginalProbability hA hε ho a hc ha hR hn)
      (conditionalMeanMap hA hε ho a hc ha hR hn ha₁ hC hg hb hconv u) =ᵐ[
        (marginalProbability hA hε ho a hc ha hR hn).measure]
          fiberAverage A ε a (scalarMap (jointProbability hA hε ho a hc ha hR hn) u) :=
  conditionalScalar_ae hA hε ho a hc ha hR hn u.val

theorem conditionalMeanMap_gradient (u : graph (jointProbability hA hε ho a hc ha hR hn)) :
    gradientMap (marginalProbability hA hε ho a hc ha hR hn)
      (conditionalMeanMap hA hε ho a hc ha hR hn ha₁ hC hg hb hconv u) =ᵐ[
        (marginalProbability hA hε ho a hc ha hR hn).measure]
          meanGradient A ε a (scalarMap (jointProbability hA hε ho a hc ha hR hn) u)
            (gradientMap (jointProbability hA hε ho a hc ha hR hn) u) :=
  conditionalGradient_ae hA hε ho a hc ha hR hn ha₁ hC hg u.val

include hA hε ho hc ha hR hn ha₁ hC hg hb hconv in
theorem conditionalMean_hasH1Gradient {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hw : HasH1Gradient (Cylinder.domain A B) F G) :
    HasH1Gradient B (fiberAverage A ε a F) (meanGradient A ε a F G) := by
  let J := jointProbability hA hε ho a hc ha hR hn
  let M := marginalProbability hA hε ho a hc ha hR hn
  let u := ofHasH1Gradient J hw
  have hm := (mem_graph_iff M _).mp
    (conditionalAmbient_ofHasH1Gradient_mem hA hε ho a hc ha hR hn ha₁ hC hg hb hconv hw)
  have hs := (conditionalScalar_ae hA hε ho a hc ha hR hn u.val).trans
    (probability_fiberAverage_congr hA hε ho a hc ha hR hn (scalar_ofHasH1Gradient J hw))
  have hv := (conditionalGradient_ae hA hε ho a hc ha hR hn ha₁ hC hg u.val).trans
    (meanGradient_congr hA hε ho a hc ha hR hn
      (scalar_ofHasH1Gradient J hw) (gradient_ofHasH1Gradient J hw))
  exact hm.congr (M.base_absolutelyContinuous.ae_eq hs) (M.base_absolutelyContinuous.ae_eq hv)

theorem conditionalMeanMap_energy (u : graph (jointProbability hA hε ho a hc ha hR hn)) :
    energy (marginalProbability hA hε ho a hc ha hR hn)
      (conditionalMeanMap hA hε ho a hc ha hR hn ha₁ hC hg hb hconv u)
      (conditionalMeanMap hA hε ho a hc ha hR hn ha₁ hC hg hb hconv u) =
        ∫ y, ‖meanGradient A ε a (scalarMap (jointProbability hA hε ho a hc ha hR hn) u)
          (gradientMap (jointProbability hA hε ho a hc ha hR hn) u) y‖ ^ 2
            ∂(marginalProbability hA hε ho a hc ha hR hn).measure := by
  rw [energy, real_inner_self_eq_norm_sq, BoundedWeight.l2_norm_sq_integral]
  exact integral_congr_ae ((conditionalMeanMap_gradient hA hε ho a hc ha hR hn ha₁ hC hg hb hconv u).mono
    fun _ hy => congrArg (fun v => ‖v‖ ^ 2) hy)

theorem conditionalMeanMap_dimension_energy_bound
    (u : graph (jointProbability hA hε ho a hc ha hR hn))
    (K₁ : ℝ) (hg₁ : ∀ y ∈ B, ‖gradient a y‖ ≤ K₁ / Real.sqrt n) {s : ℝ} (hs : 0 < s) :
    energy (marginalProbability hA hε ho a hc ha hR hn)
      (conditionalMeanMap hA hε ho a hc ha hR hn ha₁ hC hg hb hconv u)
      (conditionalMeanMap hA hε ho a hc ha hR hn ha₁ hC hg hb hconv u) ≤
        (1 + s) * (∫ z, ‖Cylinder.transverse n (gradientMap (jointProbability hA hε ho a hc ha hR hn) u z)‖ ^ 2
          ∂(jointProbability hA hε ho a hc ha hR hn).measure) +
        (1 + s⁻¹) * (A ^ 2 * K₁ ^ 2 / n) *
          ∫ y, conditionalVariance A ε a (scalarMap (jointProbability hA hε ho a hc ha hR hn) u) y
            ∂(marginalProbability hA hε ho a hc ha hR hn).measure := by
  rw [conditionalMeanMap_energy]
  exact meanGradient_dimension_energy_bound hA hε ho a hc ha hR hn ha₁
    (Lp.memLp _) (Lp.memLp _) K₁ hg₁ hs

end HotSpots.ConditionalKernel
