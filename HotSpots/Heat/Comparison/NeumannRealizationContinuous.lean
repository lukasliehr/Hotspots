import HotSpots.Heat.Gradient.FiniteHeatRealization
import HotSpots.Heat.Continuity.NeumannContinuousHeat
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient

/-! Identify a positive-strip classical realization with the actual
continuous heat at every closed-domain point, and transfer its sharp
Lipschitz estimate to its classical spatial gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.ClassicalPDE.NeumannRealizationOn
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} {W : Weight D} {hd : 0 < d}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {hc : Convex ℝ D} {hn : D.Nonempty}
  {q U : Space d → ℝ} {c : ℝ} {F : ℝ × Space d → ℝ} {J : Set ℝ}
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
  {LU : ℝ≥0} (hUL : LipschitzOnWith LU U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
  {f : C(closure D, ℝ)}
  (hF : NeumannRealizationOn W hd ho hb hc hn q c U (closureInput W ho hb f) F J)
  (hcl : closure D = {x | q x ≤ c})

include hF hcl

theorem continuous_value {t : ℝ≥0} (ht : (t : ℝ) ∈ J) (x : closure D) :
    F ((t : ℝ), x.1) = continuousNeumannHeat W hd ho hb hc hn hUL hUc hw t f x := by
  have hrep := hF.represents t ht
  have hinput := continuousNeumannHeat_input W hd ho hb hc hn hUL hUc hw t f
  have hclosure := closureInputValue_ae W ho hb
    (continuousNeumannHeat W hd ho hb hc hn hUL hUc hw t f)
  change closureInput W ho hb (continuousNeumannHeat W hd ho hb hc hn hUL hUc hw t f)
    =ᵐ[W.measure] closureExtend (continuousNeumannHeat W hd ho hb hc hn hUL hUc hw t f) at hclosure
  rw [hinput] at hclosure
  have he := DomainBasics.continuous_representatives_agree ho
    (hF.continuous_slice hcl ht) (closureExtend_continuousOn _)
    (W.ae_iff.mp (hrep.symm.trans hclosure))
  exact (he x.2).trans (closureExtend_apply _ x.2)

theorem gradient_le_of_lipschitz {t : ℝ≥0} (ht : (t : ℝ) ∈ J) {L : ℝ≥0}
    (hLip : LipschitzWith L (continuousNeumannHeat W hd ho hb hc hn hUL hUc hw t f))
    {x : Space d} (hx : x ∈ D) : ‖gradient (spatialSlice F t) x‖ ≤ (L : ℝ) := by
  apply LipschitzAnalysis.norm_gradient_le_on ho _ hx
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have hycl : y ∈ closure D := subset_closure hy
  have hzcl : z ∈ closure D := subset_closure hz
  have hh := hLip.dist_le_mul (⟨y, hycl⟩ : closure D) ⟨z, hzcl⟩
  simpa only [← hF.continuous_value hUL hUc hw hcl ht ⟨y, hycl⟩,
    ← hF.continuous_value hUL hUc hw hcl ht ⟨z, hzcl⟩, Subtype.dist_eq,
    spatialSlice] using hh

end HotSpots.ClassicalPDE.NeumannRealizationOn
