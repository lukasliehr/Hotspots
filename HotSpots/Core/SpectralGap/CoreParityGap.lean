import HotSpots.Core.SpectralGap.CoreParitySpectrum

/-! The precise parity-gap corollary for the actual core and the constructed detector. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped ContDiff NNReal

namespace HotSpots.CoreParity

open Cylinder WeightedSobolev

variable {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
  (hcompact : HasCompactSupport ψ) (hb : 2 ≤ b) (β : ℝ)

include hcompact in
theorem eventually_simple_odd_first (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β) :
    ∀ᶠ n in atTop, ∀ hn : 0 < n,
      firstValue hD (hψ.of_le (by simp)) hb β hn = CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n ∧
      Module.finrank ℝ (Variational.formEigenspace (scalarMap (probability hD (hψ.of_le (by simp)) hb β hn))
        (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n)) = 1 ∧
      ∃ u : graph (probability hD (hψ.of_le (by simp)) hb β hn),
        IsFormEigenfunction (probability hD (hψ.of_le (by simp)) hb β hn)
          (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n) u ∧
        weightedGraphReflection (probability hD (hψ.of_le (by simp)) hb β hn)
          (probability_symmetry hD (hψ.of_le (by simp)) hb β hn) u = -u ∧
        (∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
          0 < scalarMap (probability hD (hψ.of_le (by simp)) hb β hn) u z) ∧
        (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
          scalarMap (probability hD (hψ.of_le (by simp)) hb β hn) u z < 0) := by
  filter_upwards [eventual_gap_conditions hD hψ hcompact hb β hβ hneg] with n hn'
  intro hn
  exact ⟨firstValue_eq_core hD hb β hψ hcompact hn hn'.1 hn'.2.1 hn'.2.2.1 hn'.2.2.2,
    ground_finrank hD hb β hψ hcompact hn hn'.1 hn'.2.1 hn'.2.2.1 hn'.2.2.2,
    odd_ground_exists hD (hψ.of_le (by simp)) hb β hn⟩

omit hψ hcompact β in
theorem detector_simple_odd_first (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ hn : 0 < n,
      firstValue hD (CoreMixed.detector_contDiff astar hδ) hb
        (Detector.gaussianMargin (Detector.width astar δ)) hn = CoreMixed.detectorValue hD.le hb astar hδ n ∧
      Module.finrank ℝ (Variational.formEigenspace
        (scalarMap (probability hD (CoreMixed.detector_contDiff astar hδ) hb
          (Detector.gaussianMargin (Detector.width astar δ)) hn))
        (CoreMixed.detectorValue hD.le hb astar hδ n)) = 1 ∧
      ∃ u : graph (probability hD (CoreMixed.detector_contDiff astar hδ) hb
          (Detector.gaussianMargin (Detector.width astar δ)) hn),
        IsFormEigenfunction (probability hD (CoreMixed.detector_contDiff astar hδ) hb
          (Detector.gaussianMargin (Detector.width astar δ)) hn) (CoreMixed.detectorValue hD.le hb astar hδ n) u ∧
        weightedGraphReflection (probability hD (CoreMixed.detector_contDiff astar hδ) hb
          (Detector.gaussianMargin (Detector.width astar δ)) hn)
          (probability_symmetry hD (CoreMixed.detector_contDiff astar hδ) hb
            (Detector.gaussianMargin (Detector.width astar δ)) hn) u = -u ∧
        (∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
          0 < scalarMap (probability hD (CoreMixed.detector_contDiff astar hδ) hb
            (Detector.gaussianMargin (Detector.width astar δ)) hn) u z) ∧
        (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
          scalarMap (probability hD (CoreMixed.detector_contDiff astar hδ) hb
            (Detector.gaussianMargin (Detector.width astar δ)) hn) u z < 0) :=
  eventually_simple_odd_first hD (Detector.testFunction_properties astar hδ).2.1
    (Detector.testFunction_properties astar hδ).2.2.1 hb (Detector.gaussianMargin (Detector.width astar δ))
    (Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1)
    (Detector.testFunction_gaussian astar hδ (by norm_num : (1 / 2 : ℝ≥0) ∈ Icc (1 / 2) 1))

end HotSpots.CoreParity
