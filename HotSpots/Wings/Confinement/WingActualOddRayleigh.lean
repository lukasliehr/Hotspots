import HotSpots.Wings.Confinement.WingOddRayleigh
import HotSpots.Wings.Geometry.WingShiftedExtension
import HotSpots.Core.SpectralGap.CoreSpectralDischarge

/-! Discharge the wing upper limit with the constructed odd core ground. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal ContDiff Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem core_odd_rayleigh {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)
    {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E) {s : ℝ}
    (he : ∀ z, E (reflection n z) = E z)
    (hshift : ∀ z ∈ closure (CorePotential.core n),
      E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z) :
    limsup (firstValue hc hm hM hn hE) atTop ≤ CoreMixed.coreValue hD.le hψ hb β n ∧
      (∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell ≤ CoreMixed.coreValue hD.le hψ hb β n + 1) := by
  obtain ⟨a, ha, hscale⟩ := CoreParity.shifted_core_density_scale hn hD hψ hb β hshift
  obtain ⟨u, _, hu, hodd, _, _⟩ := CoreParity.normalized_odd_ground_exists hD hψ hb β hn
  exact odd_rayleigh_upper hc hm hM hn hE he hP (CoreParity.probability hD hψ hb β hn)
    (CoreParity.probability_symmetry hD hψ hb β hn) ha hscale u hu hodd

theorem actual_wing_odd_rayleigh {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β : ℝ) {b D : ℝ} (hb : 2 ≤ b)
    {n : ℕ} (hn : 0 < n)
    (hstrong : (CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    let hD := CoreParity.diffusion_pos hstrong
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
      ConvexOn ℝ univ E ∧ (∀ z, E (reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
      limsup (firstValue hc.le hm hM hn hE) atTop ≤ CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n ∧
      (∀ᶠ ell : ℝ in atTop,
        firstValue hc.le hm hM hn hE ell ≤ CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n + 1) := by
  obtain ⟨K, E, s, hE, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β
    GaussianStatistics.baselineExcess hb hn hstrong hN m
  exact ⟨K, E, s, hE, hV, hR, hA, hP,
    core_odd_rayleigh hn (CoreParity.diffusion_pos hstrong) (hψ.of_le (by simp)) hb β hc.le hm hM hE hR hA
      (fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (hP z (core_subset_wing_neighborhood hn hm (subset_closure hz))))⟩

end HotSpots.Wing
