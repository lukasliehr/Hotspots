import HotSpots.Barrel.OuterTrace.BarrelExponentialComparison
import HotSpots.Core.SpectralGap.WeightedEigenEnergy

/-! Essential and pointwise versions of the actual barrel comparison. -/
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
  {T c L lam : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (hc : L + 1 < c)
  (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p)
  (hgap : L < (p : ℝ) / (8 * T))
  (hlarge : 2 * c ^ 2 * T / p ≤ c - L - 1) (hlam : lam ≤ L)

local notation "V" => W.onBarrel p ho hR
local notation "Tr" => outerTrace hp W ho hR hD hconc hpositive hbound
local notation "S" => outerMixedSpace hp W ho hR hD hconc hpositive hbound
local notation "ν" => rayParameterMeasure p D R W.ennDensity

include hT hL hc hCT hgap hlarge hlam

theorem exponential_residual_essential {delta eta : ℝ} (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (z : graph V) (hztrace : ∀ᵐ y ∂ν, |Tr z y| ≤ delta)
    (hzweak : ∀ v : S, (∀ᵐ x ∂(V).measure, 0 ≤ scalarMap V v.val x) →
      |energy V z v.val - lam * inner ℝ (scalarMap V z) (scalarMap V v.val)| ≤
        eta * ∫ x, scalarMap V v.val x ∂(V).measure) :
    MemLp (scalarMap V z) (⊤ : ENNReal) (V).measure ∧
      (eLpNorm (scalarMap V z) (⊤ : ENNReal) (V).measure).toReal ≤
        Real.exp (c * T) * (delta + eta) := by
  have hb := exponential_residual_bound hp W ho hR hD hconc hpositive hbound
    hT hL hc hCT hgap hlarge hlam hd he z hztrace hzweak
  have hbn : ∀ᵐ x ∂(V).measure, ‖scalarMap V z x‖ ≤ Real.exp (c * T) * (delta + eta) := by
    simpa only [Real.norm_eq_abs] using hb
  refine ⟨OrderL2.memLp_top_of_ae_norm_bound _ _ hbn, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (OrderL2.eLpNorm_top_of_ae_norm_bound _ _ hbn)
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (add_nonneg hd he))] using h

theorem exponential_residual_continuous {delta eta : ℝ} (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (z : graph V) (hztrace : ∀ᵐ y ∂ν, |Tr z y| ≤ delta)
    (hzweak : ∀ v : S, (∀ᵐ x ∂(V).measure, 0 ≤ scalarMap V v.val x) →
      |energy V z v.val - lam * inner ℝ (scalarMap V z) (scalarMap V v.val)| ≤
        eta * ∫ x, scalarMap V v.val x ∂(V).measure)
    {f : Space (k + p) → ℝ} (hf : ContinuousOn f (closure (domain p D R)))
    (hrep : scalarMap V z =ᵐ[(V).measure] f) :
    ∀ x ∈ closure (domain p D R), |f x| ≤ Real.exp (c * T) * (delta + eta) := by
  have hb := exponential_residual_bound hp W ho hR hD hconc hpositive hbound
    hT hL hc hCT hgap hlarge hlam hd he z hztrace hzweak
  have hbn : ∀ᵐ x ∂volume.restrict (domain p D R),
      ‖f x‖ ≤ Real.exp (c * T) * (delta + eta) := by
    apply (V).ae_iff.mp
    filter_upwards [hb, hrep] with x hx heq
    simpa only [heq, Real.norm_eq_abs] using hx
  simpa only [Real.norm_eq_abs] using
    DomainBasics.closure_norm_le_of_ae (domain_open p ho hR) hf hbn

theorem exponential_eigenfunction_bound {u : graph V} (hu : IsFormEigenfunction V lam u)
    (htrace : MemLp (Tr u) (⊤ : ENNReal) ν) :
    ∀ᵐ x ∂(V).measure, |scalarMap V u x| ≤
      Real.exp (c * T) * (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := by
  have ht : ∀ᵐ y ∂ν, |Tr u y| ≤ (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := by
    simpa only [Real.norm_eq_abs] using OrderL2.ae_norm_le_essential (Tr u) htrace
  have hw (v : S) (_ : ∀ᵐ x ∂(V).measure, 0 ≤ scalarMap V v.val x) :
      |energy V u v.val - lam * inner ℝ (scalarMap V u) (scalarMap V v.val)| ≤
        (0 : ℝ) * ∫ x, scalarMap V v.val x ∂(V).measure := by
    rw [← variational_energy, hu.2 v.val]
    simp only [sub_self, abs_zero, zero_mul, le_refl]
  simpa only [add_zero] using
    exponential_residual_bound hp W ho hR hD hconc hpositive hbound hT hL hc hCT hgap hlarge
      hlam ENNReal.toReal_nonneg (le_refl 0) u ht hw

theorem exponential_eigenfunction_essential {u : graph V} (hu : IsFormEigenfunction V lam u)
    (htrace : MemLp (Tr u) (⊤ : ENNReal) ν) :
    MemLp (scalarMap V u) (⊤ : ENNReal) (V).measure ∧
      (eLpNorm (scalarMap V u) (⊤ : ENNReal) (V).measure).toReal ≤
        Real.exp (c * T) * (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := by
  have hb := exponential_eigenfunction_bound hp W ho hR hD hconc hpositive hbound
    hT hL hc hCT hgap hlarge hlam hu htrace
  have hbn : ∀ᵐ x ∂(V).measure, ‖scalarMap V u x‖ ≤
      Real.exp (c * T) * (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := by
    simpa only [Real.norm_eq_abs] using hb
  refine ⟨OrderL2.memLp_top_of_ae_norm_bound _ _ hbn, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (OrderL2.eLpNorm_top_of_ae_norm_bound _ _ hbn)
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)] using h

theorem exponential_eigenfunction_trace_pos {u : graph V} (hu : IsFormEigenfunction V lam u)
    (htrace : MemLp (Tr u) (⊤ : ENNReal) ν) :
    0 < (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := by
  have hnonneg : 0 ≤ (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := ENNReal.toReal_nonneg
  by_contra h
  have hzero : (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal = 0 :=
    le_antisymm (not_lt.mp h) hnonneg
  have hb := exponential_eigenfunction_bound hp W ho hR hD hconc hpositive hbound
    hT hL hc hCT hgap hlarge hlam hu htrace
  apply hu.1
  apply Lp.ext
  filter_upwards [hb, Lp.coeFn_zero ℝ 2 (V).measure] with x hx hz
  rw [hz, Pi.zero_apply]
  simpa only [hzero, mul_zero, abs_nonpos_iff] using hx

theorem exponential_eigenfunction_continuous {u : graph V} (hu : IsFormEigenfunction V lam u)
    (htrace : MemLp (Tr u) (⊤ : ENNReal) ν)
    {f : Space (k + p) → ℝ} (hf : ContinuousOn f (closure (domain p D R)))
    (hrep : scalarMap V u =ᵐ[(V).measure] f) :
    ∀ x ∈ closure (domain p D R), |f x| ≤
      Real.exp (c * T) * (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := by
  have hb := exponential_eigenfunction_bound hp W ho hR hD hconc hpositive hbound
    hT hL hc hCT hgap hlarge hlam hu htrace
  have hbn : ∀ᵐ x ∂volume.restrict (domain p D R),
      ‖f x‖ ≤ Real.exp (c * T) * (eLpNorm (Tr u) (⊤ : ENNReal) ν).toReal := by
    apply (V).ae_iff.mp
    filter_upwards [hb, hrep] with x hx heq
    simpa only [heq, Real.norm_eq_abs] using hx
  simpa only [Real.norm_eq_abs] using
    DomainBasics.closure_norm_le_of_ae (domain_open p ho hR) hf hbn

end HotSpots.Barrel
