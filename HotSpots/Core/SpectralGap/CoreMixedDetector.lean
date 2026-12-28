import HotSpots.Core.SpectralGap.CoreMixedActual

/-! The actual constructed detector discharges every premise of the core eigenvalue limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.CoreMixed

theorem detector_contDiff (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (Detector.testFunction astar δ hδ) :=
  (Detector.testFunction_properties astar hδ).2.1.of_le (by simp)

variable {D b δ : ℝ} (hD : 0 ≤ D) (hb : 2 ≤ b) (astar : ℝ) (hδ : 0 < δ)

def detectorValue : ℕ → ℝ :=
  coreValue hD (detector_contDiff astar hδ) hb (Detector.gaussianMargin (Detector.width astar δ))

theorem detectorValue_asymptotics :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n in atTop,
      0 ≤ detectorValue hD hb astar hδ n - baselineSequence D n ∧
        detectorValue hD hb astar hδ n - baselineSequence D n ≤ C * Real.exp (-c * n)) ∧
      Tendsto (detectorValue hD hb astar hδ) atTop (𝓝 IntervalBaseline.eigenvalue) :=
  core_asymptotics hD (detector_contDiff astar hδ) hb
    (Detector.gaussianMargin (Detector.width astar δ))
    (Detector.testFunction_properties astar hδ).2.2.1
    (Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1)
    (Detector.testFunction_gaussian astar hδ (by norm_num : (1 / 2 : ℝ≥0) ∈ Icc (1 / 2) 1))

end HotSpots.CoreMixed
