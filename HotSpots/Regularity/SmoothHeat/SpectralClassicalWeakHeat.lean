import HotSpots.Regularity.SmoothHeat.SpectralArrayNeumann
import HotSpots.Regularity.SmoothHeat.SpectralSpaceTimeSmooth
import HotSpots.Regularity.SmoothHeat.ClassicalNeumannRepresentative

/-! The constructed finite-smooth heat representative satisfies the actual
all-H1-test Neumann identity with minus its next time derivative as source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev
open Spectral ClassicalPDE
variable {d r K : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}
  (A : SpectralArrayData W s r) (E : WeakArray.CkExtensionData D D K (2 * r))

theorem spaceTimeJet_neumann (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hr : 1 ≤ 2 * r) (hK : 1 ≤ K) {w : Space d → ℝ}
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    NeumannEquation D w (gradient (spatialSlice (spaceTimeJet A E k [] (by simp) f) t))
      (fun x => -spatialSlice (spaceTimeJet A E (k + 1) [] (by simp) f) t x) := by
  have hw : AEStronglyMeasurable w (volume.restrict D) :=
    W.measurable.coe_nnreal_real.aestronglyMeasurable.congr hdensity
  have hb : ∀ᵐ x ∂volume.restrict D, ‖w x‖ ≤ (W.upper : ℝ) := by
    filter_upwards [hdensity, W.upper_bound] with x hx hu
    rw [← hx, Real.norm_of_nonneg (W.density x).coe_nonneg]
    exact_mod_cast hu
  have heq := A.heatLimit_neumann hD hr hdensity hw hb k ht f
  have hv : ContDiff ℝ 1 (E.value (A.heatLimit k t f)) :=
    (E.regular _).of_le (by exact_mod_cast hK)
  have he : Sobolev.scalarMap D (WeakArray.toSobolev hD hr (A.heatLimit k t f)) =ᵐ[volume.restrict D]
      E.value (A.heatLimit k t f) := by
    rw [WeakArray.toSobolev_scalar]
    exact (E.agreement _).symm
  have h := heq.contDiff_representative hD hbD _ hv he
  have hs : WeakArray.scalarMap D (2 * r) (-A.heatLimit (k + 1) t f) =ᵐ[volume.restrict D]
      (fun x => -E.value (A.heatLimit (k + 1) t f) x) := by
    simpa only [map_neg, Pi.neg_apply] using! (E.agreement (-A.heatLimit (k + 1) t f)).symm
  exact h.congr EventuallyEq.rfl hs

end HotSpots.WeightedSobolev
