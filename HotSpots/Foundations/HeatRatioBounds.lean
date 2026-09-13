import HotSpots.Foundations.ExtremaLimits

/-! A hot-point numerator and a uniform boundary bound give the strict finite heat ratio. -/
noncomputable section
set_option autoImplicit false
open Set
namespace HotSpots

def compactHeatRatio {X : Type*} (A B : Set X) (F : X → ℝ) : ℝ :=
  sSup (F '' A) / max 1 (sSup (F '' B))

theorem compactHeatRatio_lower {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hnB : B.Nonempty)
    {F : X → ℝ} (hFA : ContinuousOn F A) (hFB : ContinuousOn F B)
    {M : ℝ} (hM : 1 ≤ M) (hbound : ∀ x ∈ B, F x ≤ M)
    {x : X} (hx : x ∈ A) (hx0 : 0 ≤ F x) :
    F x / M ≤ compactHeatRatio A B F := by
  let den := max 1 (sSup (F '' B))
  have hd : 0 < den := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdM : den ≤ M := max_le hM (csSup_le (hnB.image F) (by
    rintro _ ⟨y, hy, rfl⟩
    exact hbound y hy))
  have hn : F x ≤ sSup (F '' A) :=
    le_csSup (hA.image_of_continuousOn hFA).bddAbove ⟨x, hx, rfl⟩
  exact (div_le_div_of_nonneg_left hx0 hd hdM).trans (div_le_div_of_nonneg_right hn hd.le)

theorem compactHeatRatio_strict_lower {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hnB : B.Nonempty)
    {F : X → ℝ} (hFA : ContinuousOn F A) (hFB : ContinuousOn F B)
    {M r : ℝ} (hM : 1 ≤ M) (hbound : ∀ x ∈ B, F x ≤ M)
    {x : X} (hx : x ∈ A) (hx0 : 0 ≤ F x) (hr : r < F x / M) :
    r < compactHeatRatio A B F :=
  hr.trans_le (compactHeatRatio_lower hA hB hnB hFA hFB hM hbound hx hx0)

end HotSpots
