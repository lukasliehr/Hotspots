import HotSpots.Barrel.Angular.BarrelAngularGraph

/-! The precise smooth-density premise for general barrels, together with
its actual discharge for the convex barrels used in the construction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev

def SmoothGraphDensity {d : ℕ} {K : Set (Space d)} (V : Weight K) : Prop :=
  ∀ u : graph V, ∃ (f : ℕ → Space d → ℝ) (hf : ∀ n, HasH1Gradient K (f n) (gradient (f n))),
    (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
      Tendsto (fun n => ofHasH1Gradient V (hf n)) atTop (𝓝 u)

theorem smoothGraphDensity_convex {d : ℕ} {K : Set (Space d)} (V : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    SmoothGraphDensity V := by
  intro u
  have he : ofHasH1Gradient V (hasH1Gradient V u) = u :=
    scalarMap_injective V ho (Lp.ext (scalar_ofHasH1Gradient V (hasH1Gradient V u)))
  obtain ⟨f, hf, hsm, ht⟩ := exists_smooth_graph_approximation V ho hb hc hn (hasH1Gradient V u)
  exact ⟨f, hf, hsm, he ▸ ht⟩

theorem smoothGraphDensity_transfer {d : ℕ} {K : Set (Space d)} (W V : Weight K)
    (ho : IsOpen K) (hd : SmoothGraphDensity W) : SmoothGraphDensity V := by
  intro u
  let T : graph W ≃L[ℝ] graph V := (graphEquiv W).symm.trans (graphEquiv V)
  obtain ⟨f, hf, hsm, ht⟩ := hd (T.symm u)
  refine ⟨f, hf, hsm, ?_⟩
  have he (n : ℕ) : T (ofHasH1Gradient W (hf n)) = ofHasH1Gradient V (hf n) := by
    change graphEquiv V ((graphEquiv W).symm (ofHasH1Gradient W (hf n))) = _
    rw [← graphEquiv_ofHasH1Gradient W ho, ContinuousLinearEquiv.symm_apply_apply,
      graphEquiv_ofHasH1Gradient V ho]
  have h := (T.continuous.tendsto _).comp ht
  rw [T.apply_symm_apply] at h
  exact h.congr he

end HotSpots.WeightedSobolev

namespace HotSpots.Barrel

open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))

theorem angularAmbient_mem_of_density (hb : Bornology.IsBounded D)
    (hd : SmoothGraphDensity (W.onBarrel p ho hR)) (u : graph (W.onBarrel p ho hR)) :
    angularAmbient hp W ho hR u.val ∈ graph (W.onBarrel p ho hR) := by
  obtain ⟨f, hf, hsm, ht⟩ := hd u
  have hv := ((graph (W.onBarrel p ho hR)).subtypeL.continuous.tendsto _).comp ht
  have hout := ((angularAmbient hp W ho hR).continuous.tendsto _).comp hv
  apply (graph_isClosed (W.onBarrel p ho hR)).mem_of_tendsto hout
  apply Eventually.of_forall
  intro i
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hsm i).2 (hsm i).1 (by simp)
  exact angularAmbient_of_smooth_mem hp W ho hR hb ((hsm i).1.of_le (by simp)) hL (hf i)

omit [NeZero p] in
theorem barrel_smoothGraphDensity (hD : IsBoundedConvexDomain D)
    (hc : ConcaveOn ℝ (closure D) R) (hpos : ∀ x ∈ closure D, 0 < R x) :
    SmoothGraphDensity (W.onBarrel p ho hR) :=
  smoothGraphDensity_convex _ (domain_open p ho hR) (domain_bounded p hD.2.2.1 hR)
    (domain_convex p hD.2.2.2 hc) (domain_nonempty p hD.1 hpos)

end HotSpots.Barrel
