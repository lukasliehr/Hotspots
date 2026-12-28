import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-! Elementary bounded-domain integrability for classical representatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)} {v : Space d → ℝ}

theorem bounded_continuous_memLp {E : Type*} [NormedAddCommGroup E]
    {f : Space d → E} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hf : ContinuousOn f (closure D)) : MemLp f 2 (volume.restrict D) := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hD.measurableSet) M
    ((ae_restrict_mem hD.measurableSet).mono fun z hz => hM z (subset_closure hz))

theorem bounded_contDiff_hasH1Gradient (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hv : ContDiff ℝ 1 v) : HasH1Gradient D v (gradient v) :=
  hasH1Gradient_of_contDiff hv
    (bounded_continuous_memLp hD hb hv.continuous.continuousOn)
    (bounded_continuous_memLp hD hb (continuous_gradient hv).continuousOn)

end HotSpots
