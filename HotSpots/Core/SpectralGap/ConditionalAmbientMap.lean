import HotSpots.Core.SpectralGap.ConditionalGradientData

/-! Conditional averaging and its candidate gradient form a continuous
linear map between the actual weighted ambient Hilbert spaces. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open WeightedSobolev

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]
  (ha₁ : ContDiffOn ℝ 1 a B) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ C)

def conditionalScalar : Ambient (jointProbability hA hε ho a hc ha hR hn) →L[ℝ]
    ScalarL2 (marginalProbability hA hε ho a hc ha hR hn) :=
  (probabilityAverageMap hA hε ho a hc ha hR hn).comp (WithLp.fstL 2 ℝ _ _)

def conditionalGradient : Ambient (jointProbability hA hε ho a hc ha hR hn) →L[ℝ]
    VectorL2 (marginalProbability hA hε ho a hc ha hR hn) :=
  ((probabilityAverageMap hA hε ho a hc ha hR hn).comp
    (((Cylinder.transverse n).compLpL 2 (jointProbability hA hε ho a hc ha hR hn).measure).comp
      (WithLp.sndL 2 ℝ _ _))) -
    ((gradientCorrectionMap hA hε ho a hc ha hR hn ha₁ hC hg).comp (WithLp.fstL 2 ℝ _ _))

def conditionalAmbient : Ambient (jointProbability hA hε ho a hc ha hR hn) →L[ℝ]
    Ambient (marginalProbability hA hε ho a hc ha hR hn) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((conditionalScalar hA hε ho a hc ha hR hn).prod
      (conditionalGradient hA hε ho a hc ha hR hn ha₁ hC hg))

theorem conditionalAmbient_fst (u : Ambient (jointProbability hA hε ho a hc ha hR hn)) :
    (conditionalAmbient hA hε ho a hc ha hR hn ha₁ hC hg u).fst =
      conditionalScalar hA hε ho a hc ha hR hn u := rfl

theorem conditionalAmbient_snd (u : Ambient (jointProbability hA hε ho a hc ha hR hn)) :
    (conditionalAmbient hA hε ho a hc ha hR hn ha₁ hC hg u).snd =
      conditionalGradient hA hε ho a hc ha hR hn ha₁ hC hg u := rfl

theorem conditionalScalar_ae (u : Ambient (jointProbability hA hε ho a hc ha hR hn)) :
    conditionalScalar hA hε ho a hc ha hR hn u =ᵐ[
      (marginalProbability hA hε ho a hc ha hR hn).measure] fiberAverage A ε a u.fst :=
  probabilityAverageMap_ae hA hε ho a hc ha hR hn u.fst

theorem conditionalGradient_ae (u : Ambient (jointProbability hA hε ho a hc ha hR hn)) :
    conditionalGradient hA hε ho a hc ha hR hn ha₁ hC hg u =ᵐ[
      (marginalProbability hA hε ho a hc ha hR hn).measure] meanGradient A ε a u.fst u.snd := by
  have ht := (probabilityAverageMap_ae hA hε ho a hc ha hR hn
    ((Cylinder.transverse n).compLpL 2 (jointProbability hA hε ho a hc ha hR hn).measure u.snd)).trans
      (probability_fiberAverage_congr hA hε ho a hc ha hR hn
        ((Cylinder.transverse n).coeFn_compLpL u.snd))
  have hx := gradientCorrectionMap_ae hA hε ho a hc ha hR hn ha₁ hC hg u.fst
  exact (Lp.coeFn_sub _ _).trans (ht.sub hx)

theorem meanGradient_congr {F F' : Space (n + 1) → ℝ} {G G' : Space (n + 1) → Space (n + 1)}
    (hs : F =ᵐ[(jointProbability hA hε ho a hc ha hR hn).measure] F')
    (hv : G =ᵐ[(jointProbability hA hε ho a hc ha hR hn).measure] G') :
    meanGradient A ε a F G =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      meanGradient A ε a F' G' := by
  have ht := probability_fiberAverage_congr hA hε ho a hc ha hR hn (hv.fun_comp (Cylinder.transverse n))
  have hx := probability_fiberCovariance_congr hA hε ho a hc ha hR hn hs
  exact ht.sub (hx.mono fun y hy => congrArg (fun t => t • gradient a y) hy)

end HotSpots.ConditionalKernel
