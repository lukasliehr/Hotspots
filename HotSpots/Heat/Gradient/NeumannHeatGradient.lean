import HotSpots.Heat.Gradient.ConvexHeatLipschitz
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient

/-! Identifying the bounded weak gradient with the actual spectral heat lift. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

theorem graph_gradient_of_closure_lipschitz (W : Weight D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (u : graph W) {L : ℝ≥0} {M : ℝ}
    (h : ClosureLipschitz W L M (scalarMap W u)) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure D) ∧
      (∀ x ∈ closure D, ‖F x‖ ≤ M) ∧ scalarMap W u =ᵐ[W.measure] F ∧
      gradientMap W u =ᵐ[W.measure] gradient F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure D) → scalarMap W u =ᵐ[W.measure] H →
        EqOn F H (closure D)) := by
  obtain ⟨F, hF, hFb, he, huniq⟩ := h.unique ho
  have hweak := LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded ho hb (hF.mono subset_closure)
  have hactual := (hasH1Gradient W u).congr (W.ae_iff.mp he) Filter.EventuallyEq.rfl
  exact ⟨F, hF, hFb, he, W.ae_iff.mpr (hactual.unique hweak ho), huniq⟩

theorem graph_gradient_bound_of_closure_lipschitz (W : Weight D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (u : graph W) {L : ℝ≥0} {M : ℝ}
    (h : ClosureLipschitz W L M (scalarMap W u)) :
    ∀ᵐ x ∂W.measure, ‖gradientMap W u x‖ ≤ (L : ℝ) := by
  obtain ⟨F, hF, _, _, he, _⟩ := graph_gradient_of_closure_lipschitz W ho hb u h
  apply W.ae_iff.mpr
  filter_upwards [W.ae_iff.mp he, ae_restrict_mem ho.measurableSet] with x hx hxD
  rw [hx]
  exact LipschitzAnalysis.norm_gradient_le_on ho (hF.mono subset_closure) hxD

variable (W : Weight D) (hd : 0 < d) (ho : IsOpen D)
  (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

def neumannHeatLift (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) : graph W :=
  Variational.heatLift (scalarMap W) (convexSpectrum W hd ho hb hc hn)
    (scalarMap_norm_le_one W) (scalarMap_injective W ho) t ht f

theorem neumannHeatLift_scalar (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    scalarMap W (neumannHeatLift W hd ho hb hc hn t ht f) = neumannHeat W hd ho hb hc hn t f :=
  Variational.heatLift_scalar _ _ _ _ _ _ _

theorem convex_heat_gradient_bound (hp : SmoothHeatPremise hd)
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) :
    ∀ᵐ x ∂W.measure,
      ‖gradientMap W (neumannHeatLift W hd ho hb hc hn t ht f) x‖ ≤ M / Real.sqrt (2 * (t : ℝ)) := by
  apply graph_gradient_bound_of_closure_lipschitz W ho hb
    (neumannHeatLift W hd ho hb hc hn t ht f)
    (L := ⟨M / Real.sqrt (2 * (t : ℝ)), by positivity⟩) (M := M)
  rw [neumannHeatLift_scalar]
  exact convex_potential_heat_lipschitz W hd ho hb hc hn hp hL hUc hw t ht f hM hf

/-- The exact essential input norm controls both the closure Lipschitz constant
and the essential norm of the actual form gradient. -/
theorem convex_heat_gradient_reduction (hp : SmoothHeatPremise hd)
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) (hf : MemLp f (⊤ : ENNReal) W.measure) :
    ClosureLipschitz W
      ⟨(eLpNorm f (⊤ : ENNReal) W.measure).toReal / Real.sqrt (2 * (t : ℝ)), by positivity⟩
      (eLpNorm f (⊤ : ENNReal) W.measure).toReal (neumannHeat W hd ho hb hc hn t f) ∧
    eLpNorm (gradientMap W (neumannHeatLift W hd ho hb hc hn t ht f)) (⊤ : ENNReal) W.measure ≤
      ENNReal.ofReal ((eLpNorm f (⊤ : ENNReal) W.measure).toReal / Real.sqrt (2 * (t : ℝ))) := by
  have hfbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ (eLpNorm f (⊤ : ENNReal) W.measure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
    simpa only [eLpNorm_exponent_top, toReal_enorm] using ENNReal.toReal_mono hf.2.ne hx
  refine ⟨convex_potential_heat_lipschitz W hd ho hb hc hn hp hL hUc hw t ht f
    ENNReal.toReal_nonneg hfbound, ?_⟩
  simpa only [eLpNorm_exponent_top] using eLpNormEssSup_le_of_ae_bound
    (convex_heat_gradient_bound W hd ho hb hc hn hp hL hUc hw t ht f ENNReal.toReal_nonneg hfbound)

end HotSpots.WeightedSobolev
