import HotSpots.Barrel.OuterTrace.BarrelOuterBarrierComparison

/-! The explicit barrel barrier gives quantitative bounds for weak residuals. -/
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
local notation "ν" => rayParameterMeasure p D R W.ennDensity

include hp hD hpositive hbound in
theorem paper_gap_le_outer_gap {T : ℝ} (hT : 0 < T)
    (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p) :
    (p : ℝ) / (8 * T) ≤ (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2) := by
  obtain ⟨x, hx⟩ := hD.1
  have hC : 0 < (C : ℝ) := (hpositive x (subset_closure hx)).trans_le (hbound x hx)
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_div_iff₀ (by positivity : 0 < 8 * T) (by positivity : 0 < 4 * (C : ℝ) ^ 2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hCT (by positivity : 0 ≤ 4 * (p : ℝ))]

theorem exponential_residual_bound {T c L lam delta eta : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hc : L + 1 < c)
    (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p)
    (hgap : L < (p : ℝ) / (8 * T))
    (hlarge : 2 * c ^ 2 * T / p ≤ c - L - 1) (hlam : lam ≤ L)
    (hd : 0 ≤ delta) (he : 0 ≤ eta) (z : graph V)
    (hztrace : ∀ᵐ y ∂ν, |Tr z y| ≤ delta)
    (hzweak : ∀ v : S, (∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v.val z) →
      |energy V z v.val - lam * inner ℝ (scalarMap V z) (scalarMap V v.val)| ≤
        eta * ∫ z, scalarMap V v.val z ∂(V).measure) :
    ∀ᵐ x ∂(V).measure, |scalarMap V z x| ≤ Real.exp (c * T) * (delta + eta) := by
  have hc0 : 0 ≤ c := by linarith
  have hlam' : lam < (p : ℝ) ^ 2 / (4 * (C : ℝ) ^ 2) :=
    (hlam.trans_lt hgap).trans_le (paper_gap_le_outer_gap hp hD hpositive hbound hT hCT)
  let q : graph V := exponentialGraph W ho hR hD T c
  have hqtrace : ∀ᵐ y ∂ν, 1 ≤ Tr q y :=
    (exponentialGraph_trace_bounds hp W ho hR hD hconc hpositive hbound hc0 hCT).mono fun _ h => h.1
  have hqweak (v : S) (hv : ∀ᵐ x ∂(V).measure, 0 ≤ scalarMap V v.val x) :
      (∫ x, scalarMap V v.val x ∂(V).measure) ≤
        energy V q v.val - lam * inner ℝ (scalarMap V q) (scalarMap V v.val) :=
    exponentialGraph_weak_supersolution hp W ho hR hD hconc hpositive hbound hL hc hCT hlarge
      hlam v.val hv v.property
  have hb := outer_barrier_residual_abs hp W ho hR hD hconc hpositive hbound hlam' hd he
    q hqtrace hqweak z hztrace hzweak
  have hq := exponentialGraph_scalar_bounds hp W ho hR hD hbound hc0 hCT
  filter_upwards [hb, hq] with x hx hqx
  have hh := mul_le_mul_of_nonneg_left hqx.2 (add_nonneg hd he)
  exact hx.trans (by simpa only [mul_comm] using hh)

end HotSpots.Barrel
