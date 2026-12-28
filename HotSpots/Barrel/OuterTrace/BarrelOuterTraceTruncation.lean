import HotSpots.Barrel.OuterTrace.BarrelOuterTrace
import HotSpots.Sobolev.Cylinder.ShiftedGraphTruncation

/-! Exact scalar lattice identities for the constructed outer trace. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

local notation "V" => W.onBarrel p ho hR
local notation "Tr" => outerTrace hp W ho hR hD hconc hpositive hbound
local notation "oK" => domain_open p ho hR
local notation "bK" => domain_bounded p (And.left (And.right (And.right hD))) hR
local notation "cK" => domain_convex p (And.right (And.right (And.right hD))) hconc
local notation "nK" => domain_nonempty p (And.left hD) hpositive

theorem outerTrace_absolute (u : graph V) :
    Tr (absolute V oK bK cK nK u) =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => |Tr u y|) :=
  outerTrace_comp hp W ho hR hD hconc hpositive hbound u _ continuous_abs
    (absolute_scalar V oK bK cK nK u)

theorem outerTrace_positivePart (u : graph V) :
    Tr (positivePart V oK bK cK nK u) =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => max (Tr u y) 0) :=
  outerTrace_comp hp W ho hR hD hconc hpositive hbound u _
    (continuous_id.max continuous_const) (positivePart_scalar V oK bK cK nK u)

theorem outerTrace_negativePart (u : graph V) :
    Tr (negativePart V oK bK cK nK u) =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => max (-Tr u y) 0) :=
  outerTrace_comp hp W ho hR hD hconc hpositive hbound u _
    (continuous_neg.max continuous_const) (negativePart_scalar V oK bK cK nK u)

theorem outerTrace_shiftedPositivePart (c : ℝ) (u : graph V) :
    Tr (shiftedPositivePart V oK bK cK nK c u) =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => max (Tr u y - c) 0) :=
  outerTrace_comp hp W ho hR hD hconc hpositive hbound u _
    ((continuous_id.sub continuous_const).max continuous_const)
    (shiftedPositivePart_scalar V oK bK cK nK c u)

theorem outerTrace_negativePart_zero (u : graph V)
    (hu : ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, 0 ≤ Tr u y) :
    Tr (negativePart V oK bK cK nK u) = 0 := by
  apply Lp.ext
  filter_upwards [outerTrace_negativePart hp W ho hR hD hconc hpositive hbound u,
    hu, Lp.coeFn_zero ℝ 2 (rayParameterMeasure p D R W.ennDensity)] with y hy hnon hz
  rw [hy, hz]
  exact max_eq_right (neg_nonpos.mpr hnon)

end HotSpots.Barrel
