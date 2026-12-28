import HotSpots.Regularity.DifferenceQuotients.WeakSupportedExtension

/-! Scalar support alone suffices for extension across artificial chart edges:
gradient uniqueness forces the gradient to vanish on the open complement. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasH1Gradient
variable {d : ℕ} {D U Ω K : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem gradient_zero_off_support (hf : HasH1Gradient U f G) (hU : IsOpen U)
    (hK : IsClosed K) (hz : ∀ᵐ x ∂volume.restrict U, x ∉ K → f x = 0) :
    ∀ᵐ x ∂volume.restrict U, x ∉ K → G x = 0 := by
  have hzero : f =ᵐ[volume.restrict (U \ K)] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hz,
      ae_restrict_mem (hU.sdiff hK).measurableSet] with x hx hmem
    exact hx hmem.2
  have hg := ((hf.restrict sdiff_subset).congr hzero (Eventually.of_forall fun _ => rfl)).unique
    (HasH1Gradient.zero (U \ K)) (hU.sdiff hK)
  have he : volume.restrict (U \ K) = (volume.restrict U).restrict Kᶜ := by
    rw [Measure.restrict_restrict hK.measurableSet.compl]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    tauto
  rw [he] at hg
  exact (ae_restrict_iff' hK.measurableSet.compl).mp hg

theorem extend_of_scalar_support (hf : HasH1Gradient U f G) (hU : IsOpen U) (hUD : U ⊆ D)
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω) (hcover : D ∩ Ω ⊆ U)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hz : ∀ᵐ x ∂volume.restrict U, x ∉ K → f x = 0) :
    HasH1Gradient D (U.indicator f) (U.indicator G) := by
  apply hf.extend_supported hU hUD hΩ hbΩ hcover hK hKΩ
  filter_upwards [hz, hf.gradient_zero_off_support hU hK.isClosed hz] with x hx hg
  exact fun h => ⟨hx h, hg h⟩

end HotSpots.HasH1Gradient
