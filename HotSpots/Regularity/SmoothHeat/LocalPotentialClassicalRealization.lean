import HotSpots.Regularity.SmoothHeat.SpectralFiniteClassicalRealization
import HotSpots.Regularity.SmoothHeat.LocalPotentialExtension

/-! The finite classical realization only requires the original potential
to be smooth on a neighborhood of the closed domain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots
open WeightedSobolev ClassicalPDE
variable {n : ℕ} {q U : Space (n + 1) → ℝ} {c : ℝ} {O : Set (Space (n + 1))}

theorem local_potential_finite_classical_realization
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O) (hU : ContDiffOn ℝ ∞ U O)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}]
      (fun x => Real.exp (-U x)))
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W)))
    (K : ℕ) (f : ScalarL2 W) :
    ∃ F : ℝ × Space (n + 1) → ℝ,
      ContDiffOn ℝ K F {p | 0 < p.1} ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x < c →
        directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
          inner ℝ (gradient U x) (gradient (spatialSlice F t) x)) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x = c →
        inner ℝ (gradient (spatialSlice F t) x)
          (NormalCoordinates.unitNormal (gradient q x)) = 0) ∧
      (∀ t : ℝ≥0, 0 < t →
        Spectral.heat s.basis (Variational.formValue (WeightedSobolev.scalarMap W) s)
          (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f =ᵐ[W.measure]
            spatialSlice F t) := by
  have hD : IsOpen {y | q y < c} := isOpen_lt hq.continuous continuous_const
  obtain ⟨V, hV, heV, hgV⟩ := local_potential_extension hD hb hO hDO hU
  have hdV : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}]
      (fun x => Real.exp (-V x)) := by
    filter_upwards [hdensity, ae_restrict_mem hD.measurableSet] with x hx hmem
    rw [hx, heV (subset_closure hmem)]
  obtain ⟨F, hF, hheat, hnormal, hrep⟩ :=
    spectral_finite_classical_realization hq hb hr hV W hdV s K f
  refine ⟨F, hF, ?_, hnormal, hrep⟩
  intro t ht x hx
  simpa only [hgV hx] using hheat t ht x hx

end HotSpots
