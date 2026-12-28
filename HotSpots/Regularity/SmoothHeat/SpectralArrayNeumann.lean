import HotSpots.Regularity.SmoothHeat.SpectralHeatArraySmooth
import HotSpots.Regularity.SmoothHeat.WeakArraySobolevOperator
import HotSpots.Regularity.SmoothHeat.NeumannEquationLimit

/-! The actual full Neumann identity passes from the finite spectral sums
to every time derivative of their strong finite-array limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev
open Spectral
variable {d r : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}
  (A : SpectralArrayData W s r)

theorem SpectralArrayData.heatJet_source_scalar (S : Finset ℕ) (k : ℕ) (t : ℝ) (f : ScalarL2 W) :
    WeakArray.scalarMap D (2 * r) (-A.heatJet S (k + 1) t f) =
      W.toBase ℝ (scalarMap W (finitePower W s S
        (fun i => heatJetFactor k (Variational.formValue (scalarMap W) s i) t * inner ℝ f (s.basis i)) 1)) := by
  rw [map_neg, heatJet, A.finite_scalar, finitePower_scalar, finitePower_scalar]
  simp only [pow_zero, mul_one, pow_one]
  rw [← map_neg]
  apply congrArg (W.toBase ℝ)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← neg_smul]
  congr 1
  unfold heatJetFactor
  rw [pow_succ]
  ring

theorem SpectralArrayData.heatJet_toSobolev (hD : IsOpen D) (hr : 1 ≤ 2 * r)
    (S : Finset ℕ) (k : ℕ) (t : ℝ) (f : ScalarL2 W) :
    WeakArray.toSobolev hD hr (A.heatJet S k t f) =
      toBaseGraph W (finitePower W s S
        (fun i => heatJetFactor k (Variational.formValue (scalarMap W) s i) t * inner ℝ f (s.basis i)) 0) := by
  apply Sobolev.scalarMap_injective hD
  rw [WeakArray.toSobolev_scalar, heatJet, A.finite_scalar]
  rfl

theorem SpectralArrayData.heatJet_neumann (hD : IsOpen D) (hr : 1 ≤ 2 * r)
    {w : Space d → ℝ} (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (S : Finset ℕ) (k : ℕ) (t : ℝ) (f : ScalarL2 W) :
    NeumannEquation D w (Sobolev.gradientMap D (WeakArray.toSobolev hD hr (A.heatJet S k t f)))
      (WeakArray.scalarMap D (2 * r) (-A.heatJet S (k + 1) t f)) := by
  rw [A.heatJet_toSobolev hD hr, A.heatJet_source_scalar]
  exact finitePower_neumann W s hdensity S _ 0

theorem SpectralArrayData.heatLimit_neumann (hD : IsOpen D) (hr : 1 ≤ 2 * r)
    {w : Space d → ℝ} (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (hw : AEStronglyMeasurable w (volume.restrict D))
    {B : ℝ} (hb : ∀ᵐ x ∂volume.restrict D, ‖w x‖ ≤ B)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    NeumannEquation D w (Sobolev.gradientMap D (WeakArray.toSobolev hD hr (A.heatLimit k t f)))
      (WeakArray.scalarMap D (2 * r) (-A.heatLimit (k + 1) t f)) := by
  apply NeumannEquation.of_tendsto hw hb
    (((WeakArray.toSobolev hD hr).continuous.tendsto _).comp (A.heatJet_tendsto k ht f))
    (A.heatJet_tendsto (k + 1) ht f).neg
  intro N
  exact A.heatJet_neumann hD hr hdensity (Finset.range N) k t f

end HotSpots.WeightedSobolev
