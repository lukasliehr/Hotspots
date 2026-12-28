import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Exact transport of bounded weighted measures by a proved
measure-preserving embedding with the matching density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.BoundedWeight

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

theorem preserving_of_density (W : BoundedWeight μ) (V : BoundedWeight ν)
    {S : α → β} (hS : MeasurableEmbedding S) (hp : MeasurePreserving S μ ν)
    (hd : W.density =ᵐ[μ] (fun x => V.density (S x))) :
    MeasurePreserving S W.measure V.measure := by
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs]
  change μ.withDensity (fun x => (W.density x : ℝ≥0∞)) (S ⁻¹' s) =
    ν.withDensity (fun x => (V.density x : ℝ≥0∞)) s
  rw [withDensity_apply _ (hp.measurable hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ x in S ⁻¹' s, (V.density (S x) : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hd] with x hx
      rw [hx]
    _ = _ := hp.setLIntegral_comp_preimage_emb hS (fun x => (V.density x : ℝ≥0∞)) s

end HotSpots.BoundedWeight
