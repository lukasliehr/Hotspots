import HotSpots.Regularity.SmoothHeat.ClassicalWeightedDivergence
import HotSpots.Regularity.SmoothHeat.SpectralClassicalWeakHeat

/-! The classical interior heat equation for the constructed positive-time
spectral representatives, with the actual next time jet as derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev
open Spectral ClassicalPDE
variable {d r K : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}
  (A : SpectralArrayData W s r) (E : WeakArray.CkExtensionData D D K (2 * r))

theorem spaceTimeJet_time (k : ℕ) (w : List (Fin d)) (hw : w.length + 1 ≤ K)
    (f : ScalarL2 W) {t : ℝ} (ht : 0 < t) (x : Space d) :
    directional timeDirection (spaceTimeJet A E k w (by omega) f) (t, x) =
      spaceTimeJet A E (k + 1) w (by omega) f (t, x) := by
  rw [directional, (spaceTimeJet_hasFDerivAt A E k w hw f ht).fderiv]
  exact jetAssemble_direction _ none

theorem spaceTimeJet_classical_heat (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hr : 1 ≤ 2 * r) (hK : 2 ≤ K) {U : Space d → ℝ}
    (hU : ContDiff ℝ 1 U)
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D]
      (fun x => Real.exp (-U x)))
    (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    ∀ x ∈ D,
      directional timeDirection (spaceTimeJet A E k [] (by simp) f) (t, x) =
        (Δ (spatialSlice (spaceTimeJet A E k [] (by simp) f) t)) x -
          inner ℝ (gradient U x)
            (gradient (spatialSlice (spaceTimeJet A E k [] (by simp) f) t) x) := by
  have hv : ContDiff ℝ 2 (spatialSlice (spaceTimeJet A E k [] (by simp) f) t) := by
    change ContDiff ℝ 2 (E.value (A.heatLimit k t f))
    exact (E.regular _).of_le (show (2 : ℕ∞ω) ≤ (K : ℕ∞ω) by exact_mod_cast hK)
  have hf : Continuous (fun x =>
      -spatialSlice (spaceTimeJet A E (k + 1) [] (by simp) f) t x) := by
    change Continuous (fun x => -E.value (A.heatLimit (k + 1) t f) x)
    simpa only [Pi.neg_apply] using! (E.regular (A.heatLimit (k + 1) t f)).continuous.neg
  have he := spaceTimeJet_neumann A E hD hbD hr (by omega) hdensity k ht f
  have hi := he.classical_interior hD hbD hU hv hf
  intro x hx
  rw [spaceTimeJet_time A E k [] (by simpa using (show 1 ≤ K by omega)) f ht x]
  simpa only [neg_neg, spatialSlice] using! (hi x hx).symm

end HotSpots.WeightedSobolev
