import HotSpots.Foundations.ActualWingProfileAssembly

/-! Uniform limits preserve the actual maximum normalization bound. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace HotSpots

theorem normalized_limit_abs_le_one {d : ℕ} {D : Set (Space d)}
    (hD : IsCompact D) (hn : D.Nonempty) {f : ℝ → Space d → ℝ} {φ : Space d → ℝ}
    (hdata : ∀ᶠ i : ℝ in atTop, ContinuousOn (f i) D ∧ 0 < maxOn D (fun x => |f i x|))
    (hlim : TendstoUniformlyOn (fun i x => f i x / maxOn D (fun z => |f i z|)) φ atTop D) :
    ∀ x ∈ D, |φ x| ≤ 1 := by
  intro x hx
  apply le_of_tendsto (hlim.tendsto_at hx).abs
  filter_upwards [hdata] with i hi
  rw [abs_div, abs_of_pos hi.2]
  apply (div_le_one hi.2).mpr
  exact (StatementAudit.maxOn_isLUB hD hn hi.1.abs).1 ⟨x, hx, rfl⟩

end HotSpots
