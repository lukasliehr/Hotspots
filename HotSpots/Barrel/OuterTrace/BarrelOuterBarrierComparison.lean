import HotSpots.Barrel.OuterTrace.BarrelOuterMixedComparison
import HotSpots.Barrel.OuterTrace.BarrelExponentialWeak

/-! Quantitative residual comparison in the actual barrel trace kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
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
local notation "ν" => rayParameterMeasure p D R W.ennDensity

theorem outer_barrier_residual_upper {lam delta eta : ℝ}
    (hlam : lam < (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2)) (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (q : graph V) (hqtrace : ∀ᵐ y ∂ν, 1 ≤ Tr q y)
    (hqweak : ∀ v : S, (∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v.val z) →
      (∫ z, scalarMap V v.val z ∂(V).measure) ≤
        energy V q v.val - lam * inner ℝ (scalarMap V q) (scalarMap V v.val))
    (z : graph V) (hztrace : ∀ᵐ y ∂ν, Tr z y ≤ delta)
    (hzweak : ∀ v : S, (∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v.val z) →
      energy V z v.val - lam * inner ℝ (scalarMap V z) (scalarMap V v.val) ≤
        eta * ∫ z, scalarMap V v.val z ∂(V).measure) :
    ∀ᵐ x ∂(V).measure, scalarMap V z x ≤ (delta + eta) * scalarMap V q x := by
  have hc : 0 ≤ delta + eta := add_nonneg hd he
  have ht : ∀ᵐ y ∂ν, 0 ≤ Tr ((delta + eta) • q - z) y := by
    rw [map_sub, map_smul]
    filter_upwards [Lp.coeFn_sub ((delta + eta) • Tr q) (Tr z),
      Lp.coeFn_smul (delta + eta) (Tr q), hqtrace, hztrace] with y hsub hsm hq hz
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hq hc]
  have hw (v : S) (hv : ∀ᵐ x ∂(V).measure, 0 ≤ scalarMap V v.val x) :
      0 ≤ energy V ((delta + eta) • q - z) v.val -
        lam * inner ℝ (scalarMap V ((delta + eta) • q - z)) (scalarMap V v.val) := by
    have hq := hqweak v hv
    have hz := hzweak v hv
    have hI : 0 ≤ ∫ x, scalarMap V v.val x ∂(V).measure := integral_nonneg_of_ae hv
    have hmul := mul_le_mul_of_nonneg_left hq hc
    simp only [energy, map_sub, map_smul, inner_sub_left, real_inner_smul_left] at hq hz hmul ⊢
    nlinarith [mul_nonneg hd hI]
  have h := outerMixed_comparison hp W ho hR hD hconc hpositive hbound hlam
    ((delta + eta) • q - z) ht hw
  rw [map_sub, map_smul] at h
  filter_upwards [h, Lp.coeFn_sub ((delta + eta) • scalarMap V q) (scalarMap V z),
    Lp.coeFn_smul (delta + eta) (scalarMap V q)] with x hx hsub hsm
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul] at hx
  linarith


theorem outer_barrier_residual_abs {lam delta eta : ℝ}
    (hlam : lam < (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2)) (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (q : graph V) (hqtrace : ∀ᵐ y ∂ν, 1 ≤ Tr q y)
    (hqweak : ∀ v : S, (∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v.val z) →
      (∫ z, scalarMap V v.val z ∂(V).measure) ≤
        energy V q v.val - lam * inner ℝ (scalarMap V q) (scalarMap V v.val))
    (z : graph V) (hztrace : ∀ᵐ y ∂ν, |Tr z y| ≤ delta)
    (hzweak : ∀ v : S, (∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v.val z) →
      |energy V z v.val - lam * inner ℝ (scalarMap V z) (scalarMap V v.val)| ≤
        eta * ∫ z, scalarMap V v.val z ∂(V).measure) :
    ∀ᵐ x ∂(V).measure, |scalarMap V z x| ≤ (delta + eta) * scalarMap V q x := by
  have hu := outer_barrier_residual_upper hp W ho hR hD hconc hpositive hbound hlam hd he
    q hqtrace hqweak z (hztrace.mono fun y hy => (le_abs_self _).trans hy)
    (fun v hv => (le_abs_self _).trans (hzweak v hv))
  have ht : ∀ᵐ y ∂ν, Tr (-z) y ≤ delta := by
    rw [map_neg]
    filter_upwards [hztrace, Lp.coeFn_neg (Tr z)] with y hy hneg
    rw [hneg, Pi.neg_apply]
    exact (neg_le_abs _).trans hy
  have hw (v : S) (hv : ∀ᵐ x ∂(V).measure, 0 ≤ scalarMap V v.val x) :
      energy V (-z) v.val - lam * inner ℝ (scalarMap V (-z)) (scalarMap V v.val) ≤
        eta * ∫ x, scalarMap V v.val x ∂(V).measure := by
    have h := (neg_le_abs _).trans (hzweak v hv)
    simp only [energy, map_neg, inner_neg_left, mul_neg] at h ⊢
    linarith only [h]
  have hl := outer_barrier_residual_upper hp W ho hR hD hconc hpositive hbound hlam hd he
    q hqtrace hqweak (-z) ht hw
  rw [map_neg] at hl
  filter_upwards [hu, hl, Lp.coeFn_neg (scalarMap V z)] with x hx hlx hn
  rw [hn, Pi.neg_apply] at hlx
  exact abs_le.mpr ⟨by linarith, hx⟩

end HotSpots.Barrel
