import HotSpots.Heat.Gradient.SmoothHeatLipschitz
import HotSpots.Heat.Gradient.HeatLipschitzLimits
import HotSpots.Heat.Approximation.SmoothConvexExhaustion

/-! The explicit finite-C4 premise, followed by the inner-domain reduction
at one fixed smooth globally convex Lipschitz potential. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open ClassicalPDE ConvexExhaustion
variable {d : ℕ}

/-- This is a hypothesis to be constructed by finite elliptic regularity. -/
def SmoothHeatPremise (hd : 0 < d) : Prop :=
  ∀ (q : Space d → ℝ) (c : ℝ) (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty),
    (∀ x, q x = c → gradient q x ≠ 0) →
    ∀ (U : Space d → ℝ), ContDiff ℝ ∞ U → ConvexOn ℝ univ U →
    ∀ (L : ℝ≥0), LipschitzWith L U →
    ∀ (W : Weight {x | q x < c}),
    (∀ᵐ x ∂volume.restrict {x | q x < c}, (W.density x : ℝ) = Real.exp (-U x)) →
    ∀ (f : ScalarL2 W), MemLp f (⊤ : ENNReal) W.measure →
    FiniteHeatRealization W hd (isOpen_lt hq.continuous continuous_const) hb
      (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn q c U f

variable {D : Set (Space d)} (W : Weight D) (hd : 0 < d) (ho : IsOpen D)
  (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem smooth_potential_heat_lipschitz (hp : SmoothHeatPremise hd)
    {U : Space d → ℝ} (hU : ContDiff ℝ ∞ U) (hUc : ConvexOn ℝ univ U)
    {L : ℝ≥0} (hL : LipschitzWith L U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) :
    ClosureLipschitz W ⟨M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ M
      (neumannHeat W hd ho hb hc hn t f) := by
  obtain ⟨a, r, hr, E, _, _⟩ := exists_canonical_smooth_exhaustion ho hb hc hn
  have hED (j : ℕ) : E.domain j ⊆ D := subset_closure.trans (E.closure_subset j)
  apply inner_heat_closure_lipschitz W hd ho hb hc hn E.domain_open hED E.domain_convex
    E.nonempty E.contains_compact t ht f hM
  intro j
  let V := W.restrictDomain (hED j)
  let m := W.measure_restrictDomain (hED j) (E.domain_open j).measurableSet
  let g : ScalarL2 V := L2Restriction.restrict m f
  have hgw : ∀ᵐ x ∂V.measure, ‖g x‖ ≤ M := by
    have hac : V.measure ≪ W.measure :=
      Measure.absolutelyContinuous_of_le (m ▸ Measure.restrict_le_self)
    filter_upwards [L2Restriction.restrict_ae m f, hac.ae_le hf] with x hx hbnd
    rwa [hx]
  have hgm : MemLp g (⊤ : ENNReal) V.measure :=
    ⟨Lp.aestronglyMeasurable g, by
      simpa only [eLpNorm_exponent_top] using
        (eLpNormEssSup_le_of_ae_bound hgw).trans_lt ENNReal.ofReal_lt_top⟩
  have hvw : ∀ᵐ x ∂volume.restrict (E.domain j), (V.density x : ℝ) = Real.exp (-U x) := by
    have he := ae_restrict_of_ae (s := E.domain j) hw
    rwa [Measure.restrict_restrict_of_subset (hED j)] at he
  exact finite_realization_lipschitz V hd (E.smooth j) (E.convex j) (hb.subset (hED j))
    (E.nonempty j) (E.regular j) hU hUc g hM hgw
    (hp (E.q j) (E.c j) (E.smooth j) (E.convex j) (hb.subset (hED j))
      (E.nonempty j) (E.regular j) U hU hUc L hL V hvw g hgm) t ht

end HotSpots.WeightedSobolev
