import HotSpots.Heat.Comparison.SpectralForcedEvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong L2 continuity of the actual convolution for integrable sources,
including at initial time. Moving time endpoints are handled by domination. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (hlam : ∀ i, 0 ≤ lam i)

def truncatedForcing (F : ℝ → H) (t s : ℝ) : H :=
  (Iic t).indicator (fun r => heat b lam hlam (t - r).toNNReal (F r)) s

theorem truncatedForcing_measurable {F : ℝ → H} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    AEStronglyMeasurable (truncatedForcing b lam hlam F t) (volume.restrict (uIoc 0 T)) := by
  have hmT : AEStronglyMeasurable (fun s : ℝ => (t - s).toNNReal) (volume.restrict (uIoc 0 T)) :=
    (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hmF : AEStronglyMeasurable F (volume.restrict (uIoc 0 T)) := hF.def'.aestronglyMeasurable
  exact ((heat_action_continuous b lam hlam).comp_aestronglyMeasurable (hmT.prodMk hmF)).indicator measurableSet_Iic

theorem truncatedForcing_norm_le (F : ℝ → H) (t s : ℝ) :
    ‖truncatedForcing b lam hlam F t s‖ ≤ ‖F s‖ := by
  by_cases hs : s ≤ t
  · simpa [truncatedForcing, hs] using heat_norm_le b lam hlam (t - s).toNNReal (F s)
  · simp [truncatedForcing, hs]

theorem truncatedForcing_continuousAt (F : ℝ → H) {t s : ℝ} (hs : s ≠ t) :
    ContinuousAt (fun r => truncatedForcing b lam hlam F r s) t := by
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have he : (fun r => truncatedForcing b lam hlam F r s) =ᶠ[𝓝 t]
        (fun r => heat b lam hlam (r - s).toNNReal (F s)) := by
      filter_upwards [eventually_gt_nhds hlt] with r hr
      simp [truncatedForcing, hr.le]
    apply (((heat_continuous b lam hlam (F s)).comp
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousAt).congr_of_eventuallyEq he
  · have he : (fun r => truncatedForcing b lam hlam F r s) =ᶠ[𝓝 t] (fun _ => (0 : H)) := by
      filter_upwards [eventually_lt_nhds hgt] with r hr
      simp [truncatedForcing, not_le.mpr hr]
    exact continuousAt_const.congr_of_eventuallyEq he

theorem truncatedForcing_integral_continuous {F : ℝ → H} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) :
    Continuous (fun t => ∫ s in (0 : ℝ)..T, truncatedForcing b lam hlam F t s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply intervalIntegral.continuousAt_of_dominated_interval
    (Eventually.of_forall (truncatedForcing_measurable b lam hlam hF))
    (Eventually.of_forall fun r => Eventually.of_forall fun s _ => truncatedForcing_norm_le b lam hlam F r s)
    hF.norm
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff]
  exact hne.mono fun s hs _ => truncatedForcing_continuousAt b lam hlam F hs

theorem truncatedForcing_integral_eq (F : ℝ → H) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..T, truncatedForcing b lam hlam F t s) = heatConvolution b lam hlam F t := by
  have hT := ht.1.trans ht.2
  rw [intervalIntegral.integral_of_le hT]
  unfold truncatedForcing
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have he : Iic t ∩ Ioc 0 T = Ioc 0 t := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · intro h; exact ⟨h.2.1, h.1⟩
    · intro h; exact ⟨h.2, h.1, h.2.trans ht.2⟩
  rw [he]
  exact (intervalIntegral.integral_of_le ht.1).symm

theorem heatConvolution_continuousOn {F : ℝ → H} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) :
    ContinuousOn (heatConvolution b lam hlam F) (Icc 0 T) := by
  apply (truncatedForcing_integral_continuous b lam hlam hF).continuousOn.congr
  intro t ht
  exact (truncatedForcing_integral_eq b lam hlam F ht).symm

theorem forcedEvolution_continuousOn (u₀ : H) {F : ℝ → H} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) :
    ContinuousOn (forcedEvolution b lam hlam u₀ F) (Icc 0 T) :=
  ((heat_continuous b lam hlam u₀).comp continuous_real_toNNReal).continuousOn.add
    (heatConvolution_continuousOn b lam hlam hF)

end HotSpots.Spectral
