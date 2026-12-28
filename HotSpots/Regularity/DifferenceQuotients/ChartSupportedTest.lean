import HotSpots.Regularity.DifferenceQuotients.BoundedVolumePullback
import HotSpots.Regularity.DifferenceQuotients.WeakSupportLocality

/-! Pushing an H1 test through a chart and extending by zero inside the
original domain is legitimate when its scalar support avoids the artificial edges. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.ChartTest
variable {d : ℕ} {D S Ω K : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem admissible (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T.symm)
    (hp : MeasurePreserving T.symm volume volume)
    (hS : IsOpen S) (hbS : Bornology.IsBounded S) (hf : HasH1Gradient S f G)
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hUD : T.symm ⁻¹' S ⊆ D) (hcover : D ∩ (T.symm ⁻¹' Ω) ⊆ T.symm ⁻¹' S)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hz : ∀ᵐ x ∂volume.restrict S, x ∉ K → f x = 0) :
    HasH1Gradient D ((T.symm ⁻¹' S).indicator (f ∘ T.symm))
      ((T.symm ⁻¹' S).indicator (fun x => VolumePullback.field T.symm x (G (T.symm x)))) := by
  have hw := VolumePullback.weak_bounded T.symm hT hp hS hbS hf
  have himage : T '' K ⊆ T.symm ⁻¹' Ω := by
    rintro _ ⟨x, hx, rfl⟩
    change T.symm (T x) ∈ Ω
    rw [T.symm_apply_apply]
    exact hKΩ hx
  apply hw.extend_of_scalar_support (hS.preimage T.symm.continuous) hUD
    (hΩ.preimage T.symm.continuous) (VolumePullback.preimage_bounded T.symm hbΩ) hcover
    (hK.image T.continuous) himage
  have ht := (VolumePullback.preserving_restrict T.symm hp S).quasiMeasurePreserving.ae hz
  filter_upwards [ht] with x hx
  intro hnot
  apply hx
  intro hmem
  exact hnot ⟨T.symm x, hmem, T.apply_symm_apply x⟩

end HotSpots.ChartTest
