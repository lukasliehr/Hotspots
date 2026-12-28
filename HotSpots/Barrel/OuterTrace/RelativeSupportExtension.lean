import HotSpots.Regularity.DifferenceQuotients.WeakSupportLocality

/-! Compact scalar support may meet the physical boundary of the target domain.
Only the artificial interface must be avoided. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter

namespace HotSpots.HasH1Gradient
variable {d : ℕ} {D U F : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem extend_of_relative_compact_support (hf : HasH1Gradient U f G)
    (hU : IsOpen U) (hUD : U ⊆ D) (hF : IsCompact F)
    (havoid : ∀ x ∈ F, x ∉ closure (D \ U))
    (hz : ∀ᵐ x ∂volume.restrict U, x ∉ F → f x = 0) :
    HasH1Gradient D (U.indicator f) (U.indicator G) := by
  obtain ⟨r, hr⟩ := hF.isBounded.subset_ball (0 : Space d)
  let Ω : Set (Space d) := (closure (D \ U))ᶜ ∩ ball (0 : Space d) r
  have ho : IsOpen Ω := isClosed_closure.isOpen_compl.inter isOpen_ball
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset inter_subset_right
  have hFΩ : F ⊆ Ω := fun x hx => ⟨havoid x hx, hr hx⟩
  have hc : D ∩ Ω ⊆ U := by
    intro x hx
    by_contra hxu
    exact hx.2.1 (subset_closure ⟨hx.1, hxu⟩)
  exact hf.extend_of_scalar_support hU hUD ho hb hc hF hFΩ hz

end HotSpots.HasH1Gradient
