import HotSpots.Wings.SpectralLimit.WingOrientedLimit

/-! Eventual simplicity, oddness, uniquely oriented actual eigenfunctions, and both L2 limits for the constructed weights. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem actual_wing_simple_odd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b)
    (hstrong : (CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    let hD := CoreParity.diffusion_pos hstrong
    ∀ᶠ n in atTop, ∀ hn : 0 < n, ∀ {c m : ℝ}, ∀ hc : 0 < c, ∀ hm : 0 < m,
      ∀ hM : (∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2),
      ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
        ConvexOn ℝ univ E ∧ (∃ he : (∀ z, E (reflection n z) = E z),
        (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s) ∧
        (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
        ∃ u : graph (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn),
          ‖scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u‖ = 1 ∧
          IsFormEigenfunction (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn)
            (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n) u ∧
          weightedGraphReflection (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn)
            (CoreParity.probability_symmetry hD (hψ.of_le (by simp)) hb β hn) u = -u ∧
          (∀ᵐ z ∂volume.restrict (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
            0 < scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u z) ∧
          (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
            scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u z < 0) ∧
          ∃ F : ∀ ell : ℝ, graph (weight hc.le hm hM hn hE ell),
            OrientedLimit hc.le hm hM hn hE he (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u F) := by
  let hD := CoreParity.diffusion_pos hstrong
  filter_upwards [actual_wing_spectral_l2 hψ hcompact hβ hneg hb hstrong] with n hnall
  intro hn c m hc hm hM
  obtain ⟨K, E, s, hE, hV, he, hA, hP, u, hnu, hu, hodd, hup, hum, hs⟩ := hnall hn hc hm hM
  obtain ⟨a, ha, hscale⟩ := CoreParity.shifted_core_density_scale hn hD (hψ.of_le (by simp)) hb β hA
  obtain ⟨F, hF⟩ := exists_oriented_limit hc.le hm hM hn hE he (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn)
    ha hscale hV
    (fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (hP z (core_subset_wing_neighborhood hn hm hz)))
    (CoreParity.probability_symmetry hD (hψ.of_le (by simp)) hb β hn) u hs hnu hodd hup hum
  exact ⟨K, E, s, hE, hV, he, hA, hP, u, hnu, hu, hodd, hup, hum, F, hF⟩

end HotSpots.Wing
