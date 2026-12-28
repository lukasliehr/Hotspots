import HotSpots.Regularity.DifferenceQuotients.WeakDifferenceConverse
import HotSpots.Regularity.DifferenceQuotients.L2ExtendedDifference
import HotSpots.Core.SpectralGap.IntervalEndpointLimit

/-! Uniform local bounds give the actual weak derivative on the whole smaller
set, including points arbitrarily near a physical flat boundary. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakPartial
variable {d : ℕ} {D S : Set (Space d)}

theorem exists_of_uniform_local_bound (hd : 0 < d) (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hc : Convex ℝ S) (hn : S.Nonempty)
    (hD : MeasurableSet D) (hSD : S ⊆ D) (f : Lp ℝ 2 (volume.restrict D)) (v : Space d)
    {ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ h : ℝ, 0 < h → h < ε → ‖L2Translation.domainDifference S hD f v h‖ ≤ C) :
    ∃ g : Scalar S, HasWeakPartial S v f g ∧ ‖g‖ ≤ C := by
  have ht : Tendsto (RealLine.endpointSequence ε) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨RealLine.endpointSequence_tendsto ε,
      Eventually.of_forall fun j => (RealLine.endpointSequence_pos hε j).ne'⟩
  obtain ⟨g, hg, hgn⟩ := exists_on_convex_of_difference_bound hd ho hb hc hn
    (L2Restriction.extend hD rfl f) v ht
    (fun j => hC _ (RealLine.endpointSequence_pos hε j) (RealLine.endpointSequence_lt hε j))
  refine ⟨g, hg.congr ?_ (EventuallyEq.rfl), hgn⟩
  exact (L2Restriction.restrict_ae (S := S) rfl _).trans
    ((L2Restriction.extend_ae_on hD f).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hSD)))

end HotSpots.WeakPartial
