import HotSpots.Foundations.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! Disjoint local almost-everywhere alternatives propagate on a connected set. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.LocalAE

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

def region (μ : Measure α) (P : α → Prop) : Set α :=
  {x | ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ ∀ᵐ y ∂μ.restrict U, P y}

theorem region_isOpen (μ : Measure α) (P : α → Prop) : IsOpen (region μ P) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U, hU, hx, hP⟩
  exact mem_of_superset (hU.mem_nhds hx) (fun y hy => ⟨U, hU, hy, hP⟩)

theorem regions_disjoint (μ : Measure α) [μ.IsOpenPosMeasure] (P Q : α → Prop)
    (hPQ : ∀ x, P x → Q x → False) : Disjoint (region μ P) (region μ Q) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨U, hU, hxU, hP⟩ ⟨V, hV, hxV, hQ⟩
  have hpos := (hU.inter hV).measure_pos μ ⟨x, hxU, hxV⟩
  have hp : ∀ᵐ y ∂μ.restrict (U ∩ V), P y :=
    hP.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
  have hq : ∀ᵐ y ∂μ.restrict (U ∩ V), Q y :=
    hQ.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
  have hf : ∀ᵐ y ∂μ.restrict (U ∩ V), False := by
    filter_upwards [hp, hq] with y hyP hyQ
    exact hPQ y hyP hyQ
  have hz : μ (U ∩ V) = 0 := by simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hf
  exact hpos.ne' hz

theorem ae_of_subset_region [SecondCountableTopology α] (μ : Measure α) (P : α → Prop)
    {K : Set α} (hK : K ⊆ region μ P) : ∀ᵐ x ∂μ.restrict K, P x := by
  have hlocal : ∀ x : K, ∃ U : Set α, IsOpen U ∧ x.val ∈ U ∧ ∀ᵐ y ∂μ.restrict U, P y :=
    fun x => hK x.property
  choose U hU hxU hP using hlocal
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨r, hr, hKr⟩ := (HereditarilyLindelofSpace.isLindelof K).elim_countable_subcover U hU hcover
  have hunion : ∀ᵐ y ∂μ.restrict (⋃ x ∈ r, U x), P y :=
    (ae_restrict_biUnion_iff U hr P).mpr (fun x _ => hP x)
  exact hunion.filter_mono (ae_mono (Measure.restrict_mono hKr le_rfl))

theorem dichotomy [SecondCountableTopology α] (μ : Measure α) [μ.IsOpenPosMeasure]
    {K : Set α} (hK : IsPreconnected K) (P Q : α → Prop) (hPQ : ∀ x, P x → Q x → False)
    (hlocal : ∀ x ∈ K, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧
      ((∀ᵐ y ∂μ.restrict U, P y) ∨ (∀ᵐ y ∂μ.restrict U, Q y))) :
    (∀ᵐ x ∂μ.restrict K, P x) ∨ (∀ᵐ x ∂μ.restrict K, Q x) := by
  have hcover : K ⊆ region μ P ∪ region μ Q := by
    intro x hx
    obtain ⟨U, hU, hxU, hUalt⟩ := hlocal x hx
    rcases hUalt with hP | hQ
    · exact Or.inl ⟨U, hU, hxU, hP⟩
    · exact Or.inr ⟨U, hU, hxU, hQ⟩
  rcases hK.subset_or_subset (region_isOpen μ P) (region_isOpen μ Q) (regions_disjoint μ P Q hPQ) hcover with hP | hQ
  · exact Or.inl (ae_of_subset_region μ P hP)
  · exact Or.inr (ae_of_subset_region μ Q hQ)

end HotSpots.LocalAE
