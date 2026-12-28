import HotSpots.Regularity.DifferenceQuotients.WeakPartialRestriction
import HotSpots.Regularity.DifferenceQuotients.WeakSupportLocality

/-! Distributional locality forces each weak directional derivative to vanish
where its scalar primitive vanishes on an open set. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {U K : Set (Space d)} {v : Space d} {f g : Space d → ℝ}

theorem zero_off_support (hf : HasWeakPartial U v f g) (hU : IsOpen U)
    (hK : IsClosed K) (hz : ∀ᵐ x ∂volume.restrict U, x ∉ K → f x = 0) :
    ∀ᵐ x ∂volume.restrict U, x ∉ K → g x = 0 := by
  have hzero : f =ᵐ[volume.restrict (U \ K)] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hz,
      ae_restrict_mem (hU.sdiff hK).measurableSet] with x hx hmem
    exact hx hmem.2
  have hzpartial : HasWeakPartial (U \ K) v (fun _ => 0) (fun _ => 0) := by
    simpa using! (HasH1Gradient.zero (U \ K)).weakPartial v
  have hg := ((hf.restrict sdiff_subset).congr hzero EventuallyEq.rfl).unique hzpartial (hU.sdiff hK)
  have he : volume.restrict (U \ K) = (volume.restrict U).restrict Kᶜ := by
    rw [Measure.restrict_restrict hK.measurableSet.compl]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    tauto
  rw [he] at hg
  exact (ae_restrict_iff' hK.measurableSet.compl).mp hg

end HotSpots.HasWeakPartial
