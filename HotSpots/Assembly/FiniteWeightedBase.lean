import HotSpots.Barrel.HeatLift.PolynomialBarrelHeatPullback
import HotSpots.Wings.Transport.WingProfileHeat
import HotSpots.Assembly.HeatRatioBounds

/-! Concrete finite weighted base data, retaining the actual probability-unit eigenfunction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots
namespace Barrel.PolynomialBase

def heatRatio {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
    (T : ℝ) (f : Space k → ℝ) : ℝ := by
  letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp B.domain.2.2.1.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) := WeightedSobolev.bounded_domain_finite B.domain.2.2.1
  exact compactHeatRatio (Icc 0 T ×ˢ closure D) (Icc 0 T ×ˢ frontier D)
    (B.heatProfile B.value (continuousRestriction (closure D) f))

end Barrel.PolynomialBase

structure FiniteWeightedBase (T r : ℝ) where
  dimension : ℕ
  domain : Set (Space dimension)
  base : Barrel.PolynomialBase domain
  potential_neighborhood : ∃ U : Set (Space dimension), IsOpen U ∧ closure domain ⊆ U ∧
    ConvexOn ℝ U base.potential ∧ ∃ L : ℝ≥0, LipschitzOnWith L base.potential U
  u : WeightedSobolev.graph base.weight
  eigen : WeightedSobolev.IsFormEigenfunction base.weight base.value u
  unit : ‖WeightedSobolev.scalarMap base.weight u‖ = 1
  simple : Module.finrank ℝ (Variational.formEigenspace (WeightedSobolev.scalarMap base.weight) base.value) = 1
  phi : Space dimension → ℝ
  continuous : ContinuousOn phi (closure domain)
  represents : WeightedSobolev.scalarMap base.weight u =ᵐ[base.weight.measure] phi
  maximum_pos : 0 < maxOn (closure domain) (fun x => |phi x|)
  signed_maximum : maxOn (closure domain)
    (fun x => phi x / maxOn (closure domain) (fun x => |phi x|)) = 1
  separation : 2 * base.value * T < 1
  heat_ratio : r < base.heatRatio T
    (fun x => phi x / maxOn (closure domain) (fun x => |phi x|))

end HotSpots
