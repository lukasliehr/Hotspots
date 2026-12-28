import HotSpots.Core.SpectralGap.CoreSpectralNormalization

/-! The actual core spectral discharge, with normalized witnesses and eventual regularity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology NNReal

namespace HotSpots.CoreParity

open Cylinder WeightedSobolev

theorem diffusion_pos {ψ : ℝ → ℝ} {β d b D : ℝ}
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D) : 0 < D :=
  (div_nonneg (sq_nonneg _) (by norm_num)).trans_lt hD

variable {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
  (hcompact : HasCompactSupport ψ) (hb : 2 ≤ b) (β : ℝ)

include hcompact in
theorem core_spectral_discharge (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β)
    (hstrong : (CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    Tendsto (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β) atTop (𝓝 IntervalBaseline.eigenvalue) ∧
    ∀ᶠ n in atTop, ∀ hn : 0 < n,
      firstValue hD (hψ.of_le (by simp)) hb β hn = CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n ∧
      Module.finrank ℝ (Variational.formEigenspace (scalarMap (probability hD (hψ.of_le (by simp)) hb β hn))
        (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n)) = 1 ∧
      IsOpen (CorePotential.neighborhood n) ∧ Convex ℝ (CorePotential.neighborhood n) ∧
      closure (CorePotential.core n) ⊆ CorePotential.neighborhood n ∧
      ConvexOn ℝ (CorePotential.neighborhood n)
        (CorePotential.potential ψ β GaussianStatistics.baselineExcess b D) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K (CorePotential.potential ψ β GaussianStatistics.baselineExcess b D)
        (CorePotential.neighborhood n)) ∧
      ∃ u : graph (probability hD (hψ.of_le (by simp)) hb β hn),
        ‖scalarMap (probability hD (hψ.of_le (by simp)) hb β hn) u‖ = 1 ∧
        IsFormEigenfunction (probability hD (hψ.of_le (by simp)) hb β hn)
          (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n) u ∧
        weightedGraphReflection (probability hD (hψ.of_le (by simp)) hb β hn)
          (probability_symmetry hD (hψ.of_le (by simp)) hb β hn) u = -u ∧
        (∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
          0 < scalarMap (probability hD (hψ.of_le (by simp)) hb β hn) u z) ∧
        (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
          scalarMap (probability hD (hψ.of_le (by simp)) hb β hn) u z < 0) := by
  refine ⟨(CoreMixed.core_asymptotics hD.le (hψ.of_le (by simp)) hb β hcompact hβ hneg).2, ?_⟩
  have hdim : ∀ᶠ n : ℕ in atTop, 5 * CoreParameter.K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_simple_odd_first hD hψ hcompact hb β hβ hneg, hdim] with n hs hN
  intro hn
  have hp := CorePotential.core_contract hψ hcompact β GaussianStatistics.baselineExcess hb hn hstrong hN
  exact ⟨(hs hn).1, (hs hn).2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    normalized_odd_ground_exists hD (hψ.of_le (by simp)) hb β hn⟩

omit hD hψ hcompact β in
theorem detector_core_spectral_discharge (astar : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hstrong : (CoreParameter.K₁ (Detector.testFunction astar δ hδ)
      (Detector.gaussianMargin (Detector.width astar δ)) GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    let hD := diffusion_pos hstrong
    let hψ := CoreMixed.detector_contDiff astar hδ
    let β := Detector.gaussianMargin (Detector.width astar δ)
    Tendsto (CoreMixed.detectorValue hD.le hb astar hδ) atTop (𝓝 IntervalBaseline.eigenvalue) ∧
    ∀ᶠ n in atTop, ∀ hn : 0 < n,
      firstValue hD hψ hb β hn = CoreMixed.detectorValue hD.le hb astar hδ n ∧
      Module.finrank ℝ (Variational.formEigenspace (scalarMap (probability hD hψ hb β hn))
        (CoreMixed.detectorValue hD.le hb astar hδ n)) = 1 ∧
      IsOpen (CorePotential.neighborhood n) ∧ Convex ℝ (CorePotential.neighborhood n) ∧
      closure (CorePotential.core n) ⊆ CorePotential.neighborhood n ∧
      ConvexOn ℝ (CorePotential.neighborhood n)
        (CorePotential.potential (Detector.testFunction astar δ hδ) β GaussianStatistics.baselineExcess b D) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K
        (CorePotential.potential (Detector.testFunction astar δ hδ) β GaussianStatistics.baselineExcess b D)
        (CorePotential.neighborhood n)) ∧
      ∃ u : graph (probability hD hψ hb β hn),
        ‖scalarMap (probability hD hψ hb β hn) u‖ = 1 ∧
        IsFormEigenfunction (probability hD hψ hb β hn) (CoreMixed.detectorValue hD.le hb astar hδ n) u ∧
        weightedGraphReflection (probability hD hψ hb β hn) (probability_symmetry hD hψ hb β hn) u = -u ∧
        (∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
          0 < scalarMap (probability hD hψ hb β hn) u z) ∧
        (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
          scalarMap (probability hD hψ hb β hn) u z < 0) :=
  core_spectral_discharge (diffusion_pos hstrong) (Detector.testFunction_properties astar hδ).2.1
    (Detector.testFunction_properties astar hδ).2.2.1 hb (Detector.gaussianMargin (Detector.width astar δ))
    (Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1)
    (Detector.testFunction_gaussian astar hδ (by norm_num : (1 / 2 : ℝ≥0) ∈ Icc (1 / 2) 1)) hstrong

end HotSpots.CoreParity
