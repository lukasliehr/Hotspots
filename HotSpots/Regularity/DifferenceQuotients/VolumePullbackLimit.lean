import HotSpots.Regularity.DifferenceQuotients.SmoothVolumePullback

/-! Actual interior mollification proves the weak pullback on every buffered
subset. The derivative estimate uses the same restricted-volume transport. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.VolumePullback
variable {d : ℕ} {O V : Set (Space d)}

theorem buffered_weak (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T)
    (hp : MeasurePreserving T volume volume)
    (hO : MeasurableSet O) (hbO : Bornology.IsBounded O) (hV : MeasurableSet V)
    {b : ℝ} (hb : 0 < b) (hbuffer : ∀ x ∈ V, closedBall x b ⊆ O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ T ⁻¹' V, ‖fderiv ℝ T x‖ ≤ C) :
    HasH1Gradient (T ⁻¹' V) (f ∘ T) (fun x => field T x (G (T x))) := by
  have hVO : V ⊆ O := fun x hx => hbuffer x hx (mem_closedBall_self hb.le)
  have hfv := hf.restrict hVO
  have hm := preserving_restrict T hp V
  have hfm := hfv.1.comp_measurePreserving hm
  have hGm := hfv.2.1.comp_measurePreserving hm
  have hbfield : ∀ᵐ x ∂volume.restrict (T ⁻¹' V), ‖field T x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (T.continuous.measurable hV)] with x hx
    rw [field_norm]
    exact hbound x hx
  have hH := operator_memLp (field_continuous hT) hGm hbfield
  obtain ⟨u, hu, hs, hg⟩ := Mollification.exists_smooth_approximation hO hbO hV hb hbuffer hf
  apply Sobolev.hasH1Gradient_of_integral_tendsto (ι := ℕ) (l := atTop)
    (fun j => smooth_weak T hT (hu j).1 (hu j).2.1) hfm hH
  · have he (j : ℕ) : (∫ x in T ⁻¹' V, ‖(u j ∘ T) x - (f ∘ T) x‖ ^ 2) =
        ∫ x in V, ‖u j x - f x‖ ^ 2 :=
      hm.integral_comp T.measurableEmbedding (fun x => ‖u j x - f x‖ ^ 2)
    simpa only [he] using hs
  · apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun j => ?_) (by simpa only [mul_zero] using hg.const_mul (C ^ 2))
    have hi := operator_error_le (field_continuous hT)
      ((hu j).2.2.2.1.comp_measurePreserving hm) hGm hC hbfield
    have he : (∫ x in T ⁻¹' V, ‖gradient (u j) (T x) - G (T x)‖ ^ 2) =
        ∫ x in V, ‖gradient (u j) x - G x‖ ^ 2 :=
      hm.integral_comp T.measurableEmbedding (fun x => ‖gradient (u j) x - G x‖ ^ 2)
    simpa only [Function.comp_apply, he] using hi

end HotSpots.VolumePullback
