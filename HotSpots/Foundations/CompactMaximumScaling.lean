import HotSpots.Foundations.HeatRatioBounds

/-! Exact positive scaling of signed compact maxima. -/
noncomputable section
set_option autoImplicit false
open Set
namespace HotSpots

theorem compact_sSup_mul {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) (hn : S.Nonempty) {f : X → ℝ} (hf : ContinuousOn f S)
    {a : ℝ} (ha : 0 ≤ a) :
    sSup ((fun x => a * f x) '' S) = a * sSup (f '' S) := by
  have hsf := hS.image_of_continuousOn hf
  have hsg := hS.image_of_continuousOn ((continuousOn_const (c := a)).mul hf)
  apply le_antisymm
  · apply csSup_le (hn.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hsf.bddAbove ⟨x, hx, rfl⟩) ha
  · obtain ⟨x, hx, he⟩ := hsf.sSup_mem (hn.image f)
    rw [← he]
    exact le_csSup hsg.bddAbove ⟨x, hx, rfl⟩

end HotSpots
