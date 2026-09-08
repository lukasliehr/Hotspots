import HotSpots.Definitions

/-! Finite rational combinations of a countable Hilbert basis form a countable dense set. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.HilbertWeak

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Countable ι]

local instance : NormedSpace ℚ H := NormedSpace.restrictScalars ℚ ℝ H

theorem rational_span_dense (b : HilbertBasis ι ℝ H) :
    Dense (Submodule.span ℚ (range b) : Set H) := by
  let Q := Submodule.span ℚ (range b)
  let T := Q.topologicalClosure
  have hsmul (c : ℝ) {x : H} (hx : x ∈ T) : c • x ∈ T := by
    have hclosed : IsClosed {r : ℝ | r • x ∈ T} :=
      Q.isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const)
    exact (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))).induction_on c
      hclosed (fun q => by
        have hq := T.smul_mem q hx
        change (algebraMap ℚ ℝ q) • x ∈ T at hq
        simpa using hq)
  let P : Submodule ℝ H :=
    { carrier := T
      zero_mem' := T.zero_mem
      add_mem' := T.add_mem
      smul_mem' := fun c x hx => hsmul c hx }
  have hspan : Submodule.span ℝ (range b) ≤ P := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Q.le_topologicalClosure (Submodule.subset_span hx)
  have hclosed : IsClosed (P : Set H) := Q.isClosed_topologicalClosure
  have htop : (⊤ : Submodule ℝ H) ≤ P := by
    rw [← b.dense_span]
    exact (Submodule.span ℝ (range b)).topologicalClosure_minimal hspan hclosed
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  intro x _
  exact htop (Submodule.mem_top)

theorem rational_span_countable (b : HilbertBasis ι ℝ H) :
    (Submodule.span ℚ (range b) : Set H).Countable :=
  Set.countable_coe_iff.mp (inferInstance : Countable (Submodule.span ℚ (range b)))

theorem separable_of_basis (b : HilbertBasis ι ℝ H) : TopologicalSpace.SeparableSpace H :=
  ⟨⟨Submodule.span ℚ (range b), rational_span_countable b, rational_span_dense b⟩⟩

end HotSpots.HilbertWeak
