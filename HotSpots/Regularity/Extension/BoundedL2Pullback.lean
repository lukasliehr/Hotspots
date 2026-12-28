import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! A finite domination of the pushed measure gives an actual bounded linear
pullback on L2, together with its representative identity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.BoundedL2Pullback
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {T : α → β} {c : ℝ≥0∞}

def mapL (hT : Measurable T) (hc : c ≠ ⊤) (hbound : Measure.map T μ ≤ c • ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ T (show MeasurePreserving T μ (Measure.map T μ) from ⟨hT, rfl⟩)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hc hbound)

theorem mapL_ae (hT : Measurable T) (hc : c ≠ ⊤) (hbound : Measure.map T μ ≤ c • ν) (f : Lp ℝ 2 ν) :
    mapL hT hc hbound f =ᵐ[μ] fun x => f (T x) := by
  let hp : MeasurePreserving T μ (Measure.map T μ) := ⟨hT, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (Lp.LpToLpOfMeasureLeSMul hc hbound f) hp).trans
    (hp.quasiMeasurePreserving.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul hc hbound f))

theorem congr_ae (hT : Measurable T) (hbound : Measure.map T μ ≤ c • ν)
    {f g : β → ℝ} (he : f =ᵐ[ν] g) : (fun x => f (T x)) =ᵐ[μ] fun x => g (T x) :=
  (show Measure.QuasiMeasurePreserving T μ ν from ⟨hT, Measure.absolutelyContinuous_of_le_smul hbound⟩).ae_eq he

end HotSpots.BoundedL2Pullback
