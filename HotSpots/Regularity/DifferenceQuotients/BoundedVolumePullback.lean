import HotSpots.Regularity.DifferenceQuotients.WeakVolumePullback

/-! A global smooth chart has bounded derivative on the compact inverse image
of a bounded domain closure. Thus the weak pullback requires no extra bound hypothesis. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace HotSpots.VolumePullback
variable {d : ℕ} {O : Set (Space d)}

theorem preimage_bounded (T : Space d ≃ₜ Space d) (hb : Bornology.IsBounded O) :
    Bornology.IsBounded (T ⁻¹' O) := by
  have hK := (isCompact_of_isClosed_isBounded isClosed_closure hb.closure).image T.symm.continuous
  apply hK.isBounded.subset
  intro x hx
  exact ⟨T x, subset_closure hx, T.symm_apply_apply x⟩

theorem derivative_bound (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T)
    (hb : Bornology.IsBounded O) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ T ⁻¹' O, ‖fderiv ℝ T x‖ ≤ C := by
  have hK := isCompact_of_isClosed_isBounded isClosed_closure (preimage_bounded T hb).closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hT.continuous_fderiv (by simp)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x (subset_closure hx)).trans (le_max_left _ _)⟩

theorem weak_bounded (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T)
    (hp : MeasurePreserving T volume volume) (hO : IsOpen O) (hbO : Bornology.IsBounded O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G) :
    HasH1Gradient (T ⁻¹' O) (f ∘ T) (fun x => field T x (G (T x))) := by
  obtain ⟨C, hC, hbound⟩ := derivative_bound T hT hbO
  exact weak T hT hp hO hbO hf hC hbound

end HotSpots.VolumePullback
