import HotSpots.Heat.Approximation.CompactConvexExtension

/-! A convex Lipschitz function on a bounded convex domain has a convex global
extension, constructed by an attained compact minimum after extending to the closure. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Topology NNReal

namespace HotSpots.ConvexPotential

variable {d : ℕ} {D : Set (Space d)}

theorem convexOn_closure {f : Space d → ℝ} (hf : Continuous f) (hc : ConvexOn ℝ D f) :
    ConvexOn ℝ (closure D) f := by
  refine ⟨hc.1.closure, ?_⟩
  intro x hx y hy s t hs ht hst
  have hclosed : IsClosed {p : Space d × Space d |
      f (s • p.1 + t • p.2) ≤ s • f p.1 + t • f p.2} := by
    apply isClosed_le
    · exact hf.comp ((continuous_fst.const_smul s).add (continuous_snd.const_smul t))
    · exact ((hf.comp continuous_fst).const_smul s).add ((hf.comp continuous_snd).const_smul t)
  have hin : D ×ˢ D ⊆ {p : Space d × Space d |
      f (s • p.1 + t • p.2) ≤ s • f p.1 + t • f p.2} :=
    fun p hp => hc.2 hp.1 hp.2 hs ht hst
  have hxy : (x, y) ∈ closure (D ×ˢ D) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact (closure_minimal hin hclosed) hxy

theorem exists_global_extension (hb : Bornology.IsBounded D) (hn : D.Nonempty)
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hU : ConvexOn ℝ D U) :
    ∃ E : Space d → ℝ, LipschitzWith L E ∧ ConvexOn ℝ univ E ∧ EqOn E U D := by
  obtain ⟨F, hF, hEq⟩ := hL.extend_real
  have hconv := convexOn_closure hF.continuous (hU.congr hEq)
  let E := CompactExtension.extension hb.isCompact_closure (hn.mono subset_closure)
    (hF.lipschitzOnWith (s := closure D))
  refine ⟨E, CompactExtension.extension_lipschitz _ _ _,
    CompactExtension.extension_convex _ _ _ hconv, ?_⟩
  intro x hx
  exact (CompactExtension.extension_eq _ _ _ (subset_closure hx)).trans (hEq hx).symm

end HotSpots.ConvexPotential
