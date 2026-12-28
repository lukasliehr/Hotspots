import HotSpots.Spectrum.GroundState.LocalAEDichotomy
import Mathlib.Analysis.Calculus.Rademacher

/-! Rademacher's theorem for a locally Lipschitz function on an open set.
The existing countable local-a.e. gluing lemma controls exceptional sets. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots

theorem locallyLipschitzOn_ae_differentiableAt {n m : ℕ} {B : Set (Space n)}
    {f : Space n → Space m} (ho : IsOpen B) (hf : LocallyLipschitzOn B f) :
    ∀ᵐ y ∂volume.restrict B, DifferentiableAt ℝ f y := by
  apply LocalAE.ae_of_subset_region volume (fun y => DifferentiableAt ℝ f y)
  intro y hy
  obtain ⟨C, T, hT, hLip⟩ := hf hy
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hy)] at hT
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨Metric.ball y r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  have hd := (hLip.mono hsub).ae_differentiableWithinAt (μ := volume) Metric.isOpen_ball.measurableSet
  filter_upwards [hd, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzr
  exact hz.differentiableAt (Metric.isOpen_ball.mem_nhds hzr)

end HotSpots
