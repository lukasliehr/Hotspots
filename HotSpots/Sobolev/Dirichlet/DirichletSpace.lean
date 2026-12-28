import HotSpots.Spectrum.Forms.MixedResolvent
import HotSpots.Sobolev.Approximation.CompactInteriorWeightedApproximation
import HotSpots.Sobolev.Compactness.ConvexCompactInclusion
import HotSpots.Sobolev.Calculus.WeightedTruncation

/-! The actual compact-test Dirichlet closure in the weak graph. Compact
support membership is obtained by the already constructed interior mollifiers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

def testSpan (W : Weight D) : Submodule ℝ (graph W) :=
  Submodule.span ℝ (Set.range (testPair W))

def space (W : Weight D) : Submodule ℝ (graph W) := (testSpan W).topologicalClosure

theorem space_isClosed (W : Weight D) : IsClosed (space W : Set (graph W)) :=
  (testSpan W).isClosed_topologicalClosure

instance space_completeSpace (W : Weight D) : CompleteSpace (space W) :=
  (space_isClosed W).completeSpace_coe

theorem test_mem_space (W : Weight D) (φ : Sobolev.Test D) : testPair W φ ∈ space W :=
  (testSpan W).le_topologicalClosure (Submodule.subset_span ⟨φ, rfl⟩)

theorem testPair_eq_ofHasH1Gradient (W : Weight D) (ho : IsOpen D) (φ : Sobolev.Test D) :
    testPair W φ = ofHasH1Gradient W (hasH1Gradient_test φ.smooth φ.compact) := by
  exact graphEquiv_ofHasH1Gradient W ho _

theorem testPair_scalar (W : Weight D) (ho : IsOpen D) (φ : Sobolev.Test D) :
    scalarMap W (testPair W φ) =ᵐ[W.measure] φ := by
  rw [testPair_eq_ofHasH1Gradient W ho]
  exact scalar_ofHasH1Gradient W _

/-- Actual pairs supported, up to null sets, in some compact subset of D. -/
def compactPairs (W : Weight D) : Submodule ℝ (graph W) where
  carrier := {u | ∃ F : Set (Space d), IsCompact F ∧ F ⊆ D ∧
    ∀ᵐ x ∂W.measure, x ∉ F → scalarMap W u x = 0}
  zero_mem' := by
    refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ (2 : ENNReal) W.measure] with x hx _
    exact hx
  add_mem' := by
    intro u v hu hv
    obtain ⟨F, hF, hFD, hFu⟩ := hu
    obtain ⟨G, hG, hGD, hGv⟩ := hv
    refine ⟨F ∪ G, hF.union hG, union_subset hFD hGD, ?_⟩
    rw [map_add]
    filter_upwards [hFu, hGv, Lp.coeFn_add (scalarMap W u) (scalarMap W v)] with x hu hv he hx
    rw [he]
    change scalarMap W u x + scalarMap W v x = 0
    rw [hu (fun h => hx (Or.inl h)), hv (fun h => hx (Or.inr h)), add_zero]
  smul_mem' := by
    intro c u hu
    obtain ⟨F, hF, hFD, hFu⟩ := hu
    refine ⟨F, hF, hFD, ?_⟩
    rw [map_smul]
    filter_upwards [hFu, Lp.coeFn_smul c (scalarMap W u)] with x hu he hx
    rw [he]
    change c * scalarMap W u x = 0
    rw [hu hx, mul_zero]

theorem test_mem_compactPairs (W : Weight D) (ho : IsOpen D) (φ : Sobolev.Test D) :
    testPair W φ ∈ compactPairs W := by
  refine ⟨tsupport φ, φ.compact, φ.supported, ?_⟩
  filter_upwards [testPair_scalar W ho φ] with x hx hs
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport hs

theorem testSpan_le_compactPairs (W : Weight D) (ho : IsOpen D) :
    testSpan W ≤ compactPairs W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨φ, rfl⟩
  exact test_mem_compactPairs W ho φ

theorem compactPairs_le_space (W : Weight D) (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    compactPairs W ≤ space W := by
  intro u hu
  obtain ⟨F, hF, hFD, hz⟩ := hu
  have hh := hasH1Gradient W u
  obtain ⟨_hext, f, hf, hs, _hf0, _hG0, ht, _hp⟩ :=
    Mollification.compact_interior_weighted_approximation ho hb hF hFD hh (W.ae_iff.mp hz)
  have he : ofHasH1Gradient W hh = u := by
    apply scalarMap_injective W ho
    exact Lp.ext (scalar_ofHasH1Gradient W hh)
  rw [← he]
  apply (space_isClosed W).mem_of_tendsto (ht W)
  apply Eventually.of_forall
  intro j
  have htest := test_mem_space W (⟨f j, (hs j).1, (hs j).2.1, (hs j).2.2⟩ : Sobolev.Test D)
  rw [testPair_eq_ofHasH1Gradient W ho] at htest
  exact htest

theorem mem_space_of_compact_support (W : Weight D) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {u : graph W} {F : Set (Space d)} (hF : IsCompact F) (hFD : F ⊆ D)
    (hz : ∀ᵐ x ∂W.measure, x ∉ F → scalarMap W u x = 0) : u ∈ space W :=
  compactPairs_le_space W ho hb ⟨F, hF, hFD, hz⟩

theorem space_eq_compactPairs_closure (W : Weight D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) : space W = (compactPairs W).topologicalClosure := by
  apply le_antisymm
  · exact Submodule.topologicalClosure_mono (testSpan_le_compactPairs W ho)
  · exact (compactPairs W).topologicalClosure_minimal (compactPairs_le_space W ho hb) (space_isClosed W)

theorem scalar_inclusion_compact (W : Weight D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hc : Convex ℝ D) :
    IsCompactOperator (subspaceScalarMap W (space W)) :=
  (scalarMap_isCompactOperator W ho hb hc).comp_clm (space W).subtypeL

theorem scalar_inclusion_injective (W : Weight D) (ho : IsOpen D) :
    Function.Injective (subspaceScalarMap W (space W)) :=
  subspaceScalarMap_injective W (space W) ho

theorem scalar_inclusion_dense (W : Weight D) (ho : IsOpen D) :
    DenseRange (subspaceScalarMap W (space W)) :=
  subspaceScalarMap_denseRange W (space W) ho (space_isClosed W) (test_mem_space W)

variable (W : Weight D) (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hc : Convex ℝ D) (hn : D.Nonempty)

theorem absolute_mem_compactPairs {u : graph W} (hu : u ∈ compactPairs W) :
    absolute W ho hb hc hn u ∈ compactPairs W := by
  obtain ⟨F, hF, hFD, hz⟩ := hu
  refine ⟨F, hF, hFD, ?_⟩
  filter_upwards [hz, absolute_scalar W ho hb hc hn u] with x hx he hnot
  rw [he, hx hnot, abs_zero]

theorem absolute_mem_space {u : graph W} (hu : u ∈ space W) :
    absolute W ho hb hc hn u ∈ space W := by
  have hclosed : IsClosed {v : graph W | absolute W ho hb hc hn v ∈ space W} :=
    (space_isClosed W).preimage (absolute_continuous W ho hb hc hn)
  have hsub : (testSpan W : Set (graph W)) ⊆ {v | absolute W ho hb hc hn v ∈ space W} := by
    intro v hv
    exact compactPairs_le_space W ho hb (absolute_mem_compactPairs W ho hb hc hn
      (testSpan_le_compactPairs W ho hv))
  exact closure_minimal hsub hclosed hu

theorem positivePart_mem_space {u : graph W} (hu : u ∈ space W) :
    positivePart W ho hb hc hn u ∈ space W :=
  (space W).smul_mem _ ((space W).add_mem (absolute_mem_space W ho hb hc hn hu) hu)

theorem negativePart_mem_space {u : graph W} (hu : u ∈ space W) :
    negativePart W ho hb hc hn u ∈ space W :=
  positivePart_mem_space W ho hb hc hn ((space W).neg_mem hu)

end HotSpots.Dirichlet
