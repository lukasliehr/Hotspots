import HotSpots.Core.Normalization.CoreNormalizationHeatData

/-! The actual fiber error gives both pointwise and product-L2 lower bounds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold
variable {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
  (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)

theorem abs_error_le_fiber {z : Space (n + 1)}
    (hz : z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) :
    |error hD hψ hb β hn u z| ≤ fiberError hD hψ hb β hn u (transverse n z) := by
  have hsub : domain 4 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆
      (transverse n) ⁻¹' closure (ball (0 : Space n) (2 * Real.sqrt n)) := fun x hx => subset_closure hx.2
  have hy : transverse n z ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)) :=
    closure_minimal hsub (isClosed_closure.preimage (transverse n).continuous) hz
  have hh := le_fiberSup IntervalBaseline.length_pos (error_continuous hD hψ hb β hn u) hy (closure_axial_mem hz)
  have he : Cylinder.point n (axial n z, transverse n z) = z := Cylinder.point_coordinate n z
  rwa [he] at hh

theorem profile_sub_fiber_le_value {z : Space (n + 1)}
    (hz : z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) :
    coefficient hD hψ hb β hn u * CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) -
      fiberError hD hψ hb β hn u (transverse n z) ≤ u.value z := by
  have hh := (neg_le_abs (error hD hψ hb β hn u z)).trans (abs_error_le_fiber hD hψ hb β hn u hz)
  change -(u.value z - coefficient hD hψ hb β hn u * CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z)) ≤ _ at hh
  linarith only [hh]

variable {L : ℝ≥0} (hL : LipschitzOnWith L u.value
  (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))))

def referenceFiber : ScalarL2 (referenceWeight D hn) :=
  CoreProduct.transverseDatum IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)
    (fiberL2 hD hψ hb β hn u hL)

theorem referenceFiber_ae : referenceFiber hD hψ hb β hn u hL =ᵐ[(referenceWeight D hn).measure]
    (fun z => fiberError hD hψ hb β hn u (transverse n z)) := by
  let WI := ProductCylinderWeight.intervalWeight IntervalBaseline.length_pos 2 (D / n)
  let WB := GaussianBall.ouWeight hn
  letI : IsProbabilityMeasure WB.measure := GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn)
  exact (CoreProduct.transverseDatum_ae IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)
    (fiberL2 hD hψ hb β hn u hL)).trans
      ((ProductCylinderWeight.transverse_weighted WI WB).quasiMeasurePreserving.ae_eq (fiberL2_ae hD hψ hb β hn u hL))

theorem reference_profile_lower : ∀ᵐ z ∂(referenceWeight D hn).measure,
    coefficient hD hψ hb β hn u * profileL2 D hn z - referenceFiber hD hψ hb β hn u hL z ≤
      scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val z := by
  filter_upwards [profileL2_ae D hn, referenceFiber_ae hD hψ hb β hn u hL, referencePair_ae hD hψ hb β hn u,
    (referenceWeight D hn).ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hp hg hu hz
  rw [hp, hg, hu]
  exact profile_sub_fiber_le_value hD hψ hb β hn u (subset_closure hz)

end HotSpots.CoreNormalization
