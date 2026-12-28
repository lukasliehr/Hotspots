import HotSpots.Barrel.Angular.BarrelVectorFormula
import HotSpots.Barrel.Angular.BarrelAngularRepresentative
import HotSpots.Barrel.Angular.BarrelBaseWeight
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! The scalar and gradient projections preserve the actual weighted weak
graph, by compact smooth approximation and closedness. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace HotSpots.Barrel

open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))

def angularAmbient : Ambient (W.onBarrel p ho hR) →L[ℝ] Ambient (W.onBarrel p ho hR) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((angularProjection hp ho hR W.measurable_ennDensity).comp (WithLp.fstL 2 ℝ _ _)).prod
      ((angularVectorProjection hp ho hR W.measurable_ennDensity).comp (WithLp.sndL 2 ℝ _ _)))

theorem angularAmbient_fst (u : Ambient (W.onBarrel p ho hR)) :
    (angularAmbient hp W ho hR u).fst = angularProjection hp ho hR W.measurable_ennDensity u.fst := rfl

theorem angularAmbient_snd (u : Ambient (W.onBarrel p ho hR)) :
    (angularAmbient hp W ho hR u).snd = angularVectorProjection hp ho hR W.measurable_ennDensity u.snd := rfl

theorem angularAmbient_of_smooth_mem (hb : Bornology.IsBounded D)
    {f : Space (k + p) → ℝ} {L : ℝ≥0} (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f)
    (hg : HasH1Gradient (domain p D R) f (gradient f)) :
    angularAmbient hp W ho hR (ofHasH1Gradient (W.onBarrel p ho hR) hg).val ∈
      graph (W.onBarrel p ho hR) := by
  let V := W.onBarrel p ho hR
  have hs := angularProjection_of_representative hp ho hR W.measurable_ennDensity
    (scalarMap V (ofHasH1Gradient V hg)) (scalar_ofHasH1Gradient V hg)
  have hv := angularVectorProjection_gradient_ae hp ho hR W.measurable_ennDensity
    (gradientMap V (ofHasH1Gradient V hg)) hf hL (gradient_ofHasH1Gradient V hg)
  apply (mem_graph_iff V _).mpr
  exact (angularIntegral_hasH1Gradient hp hL (domain_open p ho hR) (domain_bounded p hb hR)).congr
    (V.base_absolutelyContinuous.ae_eq hs).symm (V.base_absolutelyContinuous.ae_eq hv).symm

theorem angularAmbient_ofHasH1Gradient_mem (hb : Bornology.IsBounded D)
    (hc : Convex ℝ (domain p D R)) (hn : (domain p D R).Nonempty)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hg : HasH1Gradient (domain p D R) f G) :
    angularAmbient hp W ho hR (ofHasH1Gradient (W.onBarrel p ho hR) hg).val ∈
      graph (W.onBarrel p ho hR) := by
  let V := W.onBarrel p ho hR
  obtain ⟨f, hf, hsm, ht⟩ := exists_smooth_graph_approximation V (domain_open p ho hR)
    (domain_bounded p hb hR) hc hn hg
  have hv := ((graph V).subtypeL.continuous.tendsto _).comp ht
  have hout := ((angularAmbient hp W ho hR).continuous.tendsto _).comp hv
  apply (graph_isClosed V).mem_of_tendsto hout
  apply Eventually.of_forall
  intro i
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hsm i).2 (hsm i).1 (by simp)
  exact angularAmbient_of_smooth_mem hp W ho hR hb ((hsm i).1.of_le (by simp)) hL (hf i)

theorem angularAmbient_mem (hb : Bornology.IsBounded D)
    (hc : Convex ℝ (domain p D R)) (hn : (domain p D R).Nonempty)
    (u : graph (W.onBarrel p ho hR)) :
    angularAmbient hp W ho hR u.val ∈ graph (W.onBarrel p ho hR) := by
  let V := W.onBarrel p ho hR
  have he : ofHasH1Gradient V (hasH1Gradient V u) = u :=
    scalarMap_injective V (domain_open p ho hR) (Lp.ext (scalar_ofHasH1Gradient V (hasH1Gradient V u)))
  have h := angularAmbient_ofHasH1Gradient_mem hp W ho hR hb hc hn (hasH1Gradient V u)
  rwa [he] at h

theorem angularAmbient_mem_convex (hD : IsBoundedConvexDomain D)
    (hc : ConcaveOn ℝ (closure D) R) (hpos : ∀ x ∈ closure D, 0 < R x)
    (u : graph (W.onBarrel p ho hR)) :
    angularAmbient hp W ho hR u.val ∈ graph (W.onBarrel p ho hR) :=
  angularAmbient_mem hp W ho hR hD.2.2.1 (domain_convex p hD.2.2.2 hc)
    (domain_nonempty p hD.1 hpos) u

end HotSpots.Barrel
