import HotSpots.Core.SpectralGap.CoreParityGap
import HotSpots.Core.SpectralGap.WeightedEigenNormalization

/-! Weighted L2 normalization of the actual odd core ground state. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped ContDiff

namespace HotSpots.CoreParity

open Cylinder WeightedSobolev

variable {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)

theorem normalized_odd_ground_exists {n : ℕ} (hn : 0 < n) :
    ∃ u : graph (probability hD hψ hb β hn),
      ‖scalarMap (probability hD hψ hb β hn) u‖ = 1 ∧
      IsFormEigenfunction (probability hD hψ hb β hn) (CoreMixed.coreValue hD.le hψ hb β n) u ∧
      weightedGraphReflection (probability hD hψ hb β hn) (probability_symmetry hD hψ hb β hn) u = -u ∧
      (∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
        0 < scalarMap (probability hD hψ hb β hn) u z) ∧
      (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
        scalarMap (probability hD hψ hb β hn) u z < 0) := by
  let W := probability hD hψ hb β hn
  obtain ⟨u, he, ho, hp, hm⟩ := odd_ground_exists hD hψ hb β hn
  refine ⟨normalizeEigen W u, normalizeEigen_norm W he, normalizeEigen_eigen W he,
    normalizeEigen_odd W (weightedGraphReflection W (probability_symmetry hD hψ hb β hn)).toContinuousLinearMap ho,
    ?_, ?_⟩
  · have hs : domain 4 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆ CorePotential.core n := by
      intro z hz
      exact ⟨⟨lt_trans (by norm_num : (-4 : ℝ) < 0) hz.1.1, hz.1.2⟩, hz.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (scalar_normalizeEigen_ae W u), hp] with z hz hpos
    rw [hz]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr he.1)) hpos
  · have hs : slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆ CorePotential.core n := by
      intro z hz
      exact ⟨⟨hz.1.1, lt_trans hz.1.2 (by norm_num : (0 : ℝ) < 4)⟩, hz.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (scalar_normalizeEigen_ae W u), hm] with z hz hneg
    rw [hz]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr he.1)) hneg

end HotSpots.CoreParity
