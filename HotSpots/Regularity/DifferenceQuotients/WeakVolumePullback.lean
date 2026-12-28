import HotSpots.Regularity.DifferenceQuotients.VolumePullbackLimit

/-! Exhausting by compact test supports gives the actual weak chain rule on
the full domain, including points arbitrarily close to its boundary. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.VolumePullback
variable {d : ℕ} {O : Set (Space d)}

theorem weak (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T)
    (hp : MeasurePreserving T volume volume) (hO : IsOpen O) (hbO : Bornology.IsBounded O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ T ⁻¹' O, ‖fderiv ℝ T x‖ ≤ C) :
    HasH1Gradient (T ⁻¹' O) (f ∘ T) (fun x => field T x (G (T x))) := by
  have hm := preserving_restrict T hp O
  have hfm := hf.1.comp_measurePreserving hm
  have hGm := hf.2.1.comp_measurePreserving hm
  have hbfield : ∀ᵐ x ∂volume.restrict (T ⁻¹' O), ‖field T x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (T.continuous.measurable hO.measurableSet)] with x hx
    rw [field_norm]
    exact hbound x hx
  refine ⟨hfm, operator_memLp (field_continuous hT) hGm hbfield, ?_⟩
  intro φ hφ hc hs v
  let V := T '' tsupport φ
  have hV : IsCompact V := hc.image T.continuous
  have hVO : V ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hs hx
  obtain ⟨b, hb, hbuffer⟩ := hV.exists_cthickening_subset_open hO hVO
  have hlocal := buffered_weak T hT hp hO.measurableSet hbO hV.measurableSet hb
    (fun x hx => (closedBall_subset_cthickening hx b).trans hbuffer) hf hC
    (fun x hx => hbound x (hVO hx))
  have hsV : tsupport φ ⊆ T ⁻¹' V := fun x hx => mem_image_of_mem T hx
  have hl (S : Set (Space d)) (hS : tsupport φ ⊆ S) :
      (∫ x in S, (f ∘ T) x * fderiv ℝ φ x v) = ∫ x, (f ∘ T) x * fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hS h))]
    simp
  have hr (S : Set (Space d)) (hS : tsupport φ ⊆ S) :
      (∫ x in S, inner ℝ (field T x (G (T x))) v * φ x) =
        ∫ x, inner ℝ (field T x (G (T x))) v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), mul_zero]
  rw [hl _ hs, hr _ hs, ← hl _ hsV, ← hr _ hsV]
  exact hlocal.2.2 φ hφ hc hsV v

end HotSpots.VolumePullback
