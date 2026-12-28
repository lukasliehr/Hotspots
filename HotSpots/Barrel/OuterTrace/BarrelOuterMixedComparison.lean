import HotSpots.Barrel.OuterTrace.BarrelOuterMixedGap
import HotSpots.Heat.Semigroup.TruncationTests
import HotSpots.Barrel.OuterTrace.ClosureOrderBounds

/-! Negative-part comparison on the actual barrel trace kernel. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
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
local notation "S" => outerMixedSpace hp W ho hR hD hconc hpositive hbound
local notation "oK" => domain_open p ho hR
local notation "bK" => domain_bounded p (And.left (And.right (And.right hD))) hR
local notation "cK" => domain_convex p (And.right (And.right (And.right hD))) hconc
local notation "nK" => domain_nonempty p (And.left hD) hpositive

theorem outerMixed_comparison {lam : ℝ}
    (hlam : lam < (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2))
    (u : graph V)
    (htrace : ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, 0 ≤ Tr u y)
    (hweak : ∀ v : S, (∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v.val z) →
      0 ≤ energy V u v.val - lam * inner ℝ (scalarMap V u) (scalarMap V v.val)) :
    ∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V u z := by
  let v := negativePart V oK bK cK nK u
  have hv0 : Tr v = 0 :=
    outerTrace_negativePart_zero hp W ho hR hD hconc hpositive hbound u htrace
  let vm : S := ⟨v, hv0⟩
  have hvpos : ∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v z :=
    negativePart_nonneg V oK bK cK nK u
  have htest := hweak vm hvpos
  have he : energy V u v = -energy V v v := negativePart_energy V oK bK cK nK u
  have hi : inner ℝ (scalarMap V u) (scalarMap V v) = -‖scalarMap V v‖ ^ 2 :=
    negativePart_inner V oK bK cK nK u
  change 0 ≤ energy V u v - lam * inner ℝ (scalarMap V u) (scalarMap V v) at htest
  rw [he, hi] at htest
  have hsq : ‖scalarMap V v‖ ^ 2 = 0 := by
    have hg := outerMixed_gap hp W ho hR hD hconc hpositive hbound vm
    change (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2) * ‖scalarMap V v‖ ^ 2 ≤ energy V v v at hg
    nlinarith [sq_nonneg ‖scalarMap V v‖]
  exact nonneg_of_negativePart_zero V oK bK cK nK u
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

theorem outerMixed_comparison_continuous {lam : ℝ}
    (hlam : lam < (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2))
    (u : graph V)
    (htrace : ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, 0 ≤ Tr u y)
    (hweak : ∀ v : S, (∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v.val z) →
      0 ≤ energy V u v.val - lam * inner ℝ (scalarMap V u) (scalarMap V v.val))
    {f : Space (k + p) → ℝ} (hf : ContinuousOn f (closure (domain p D R)))
    (he : scalarMap V u =ᵐ[(V).measure] f) :
    ∀ x ∈ closure (domain p D R), 0 ≤ f x := by
  apply DomainBasics.closure_nonneg_of_ae oK hf
  apply (V).ae_iff.mp
  filter_upwards [outerMixed_comparison hp W ho hR hD hconc hpositive hbound hlam u htrace hweak,
    he] with x hx heq
  rwa [← heq]

end HotSpots.Barrel
