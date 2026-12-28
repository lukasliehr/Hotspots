import HotSpots.Regularity.SmoothHeat.SpectralCompatibleClassicalHeat
import HotSpots.Regularity.SmoothHeat.RegularSublevelCompactInclusion

/-! Unconditional realization for the constructed full Neumann spectrum on
bounded regular sublevels. Only the actual domain, weight, and input are given. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open ClassicalPDE
variable {n : ℕ} {q U : Space (n + 1) → ℝ} {c : ℝ} {O : Set (Space (n + 1))}

theorem regular_sublevel_classical_heat
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hn : ({y | q y < c} : Set _).Nonempty)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O) (hU : ContDiffOn ℝ ∞ U O)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}]
      (fun x => Real.exp (-U x))) (f : ScalarL2 W) :
    ∃ F : ℝ × Space (n + 1) → ℝ,
      ContDiffOn ℝ ∞ F (Ioi 0 ×ˢ closure {y | q y < c}) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x < c →
        directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
          inner ℝ (gradient U x) (gradient (spatialSlice F t) x)) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x = c →
        inner ℝ (gradient (spatialSlice F t) x)
          (NormalCoordinates.unitNormal (gradient q x)) = 0) ∧
      (∀ t : ℝ≥0, 0 < t →
        Variational.heatOperator (scalarMap W) (regularSublevelSpectrum hq hb hr hn W)
          (scalarMap_norm_le_one W) t f =ᵐ[W.measure] spatialSlice F t) ∧
      (∀ K : ℕ, ∃ G : ℝ × Space (n + 1) → ℝ,
        ContDiffOn ℝ K G {p | 0 < p.1} ∧
          EqOn G F (Ioi 0 ×ˢ closure {y | q y < c})) ∧
      (∀ M : ℝ, (∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x ∈ closure {y | q y < c}, ‖F (t, x)‖ ≤ M) := by
  exact spectral_compatible_classical_heat hq hb hr hO hDO hU W hdensity
    (regularSublevelSpectrum hq hb hr hn W) f

end HotSpots.WeightedSobolev
