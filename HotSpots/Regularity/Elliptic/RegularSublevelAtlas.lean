import HotSpots.Regularity.Elliptic.RegularSublevelChart
import HotSpots.Regularity.Elliptic.FiniteBoxAtlas

/-! Every bounded smooth regular sublevel has an actual finite atlas of
volume-preserving interior boxes and boundary half boxes. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff

namespace HotSpots
variable {n : ℕ} {q : Space (n + 1) → ℝ} {c : ℝ}

theorem regular_sublevel_local_chart (hq : ContDiff ℝ ∞ q)
    (hr : ∀ x, q x = c → gradient q x ≠ 0) (x : Space (n + 1))
    (hx : x ∈ closure {y | q y < c}) : Nonempty (LocalBoxChart {y | q y < c} x) := by
  by_cases hi : q x < c
  · let T := SmoothVolumeChart.translate x
    have ho : IsOpen (T.homeomorph ⁻¹' {y | q y < c}) :=
      (isOpen_lt hq.continuous continuous_const).preimage T.homeomorph.continuous
    have h0 : (0 : Space (n + 1)) ∈ T.homeomorph ⁻¹' {y | q y < c} := by
      simpa only [T, SmoothVolumeChart.translate, Homeomorph.coe_addRight, zero_add, mem_preimage, mem_setOf_eq] using hi
    obtain ⟨R, hR, hsub⟩ := Rectangles.exists_fullBox_subset (ho.mem_nhds h0)
    refine ⟨⟨T, false, R, hR, ?_, ?_⟩⟩
    · change 0 + x = x
      exact zero_add x
    · intro y hy
      exact iff_true_intro (hsub hy)
  · have hle : q x ≤ c :=
      (closure_minimal (fun y hy => le_of_lt hy) (isClosed_le hq.continuous continuous_const)) hx
    have he : q x = c := le_antisymm hle (le_of_not_gt hi)
    obtain ⟨T, hT, R, hR, hgeom⟩ := regular_sublevel_chart hq x (hr x he)
    refine ⟨⟨T, true, R, hR, hT, ?_⟩⟩
    intro y hy
    simpa only [he, mem_setOf_eq, Bool.true_eq, ↓reduceIte] using hgeom y hy

theorem exists_regular_sublevel_atlas (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0) :
    ∃ k : ℕ, Nonempty (FiniteBoxAtlas (Fin k) n {y | q y < c}) :=
  exists_finite_box_atlas hb.isCompact_closure (regular_sublevel_local_chart hq hr)

end HotSpots
