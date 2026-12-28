import HotSpots.Wings.Confinement.SlabTraceEstimates

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots

theorem continuous_weight_square_integrable {d : ℕ} {U : Set (Space d)}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) {w f : Space d → ℝ}
    (hw : ContinuousOn w (closure U)) (hf : MemLp f 2 (volume.restrict U)) :
    IntegrableOn (fun z => w z * f z ^ 2) U := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hw
  exact hf.integrable_sq.bdd_mul ((hw.mono subset_closure).aestronglyMeasurable ho.measurableSet)
    ((ae_restrict_mem ho.measurableSet).mono fun z hz => hM z (subset_closure hz))

end HotSpots
