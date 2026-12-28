import HotSpots.Barrel.Geometry.BarrelWeights
import HotSpots.Barrel.Angular.BarrelRadiusConvex
import HotSpots.Barrel.RadialSpectrum.WeightRelativeDensity
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum

/-! The fixed convex potential and its actual exponential and polynomial
probability weights. No spectral convergence is included in the data. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel
open WeightedSobolev

structure PolynomialBase {k : ℕ} (D : Set (Space k)) where
  dimension : 0 < k
  domain : IsBoundedConvexDomain D
  potential : Space k → ℝ
  continuous : ContinuousOn potential (closure D)
  convex : ConvexOn ℝ (closure D) potential
  M : ℝ
  bounds : ∀ x ∈ closure D, 0 ≤ potential x ∧ potential x ≤ M
  L : ℝ≥0
  lipschitz : LipschitzOnWith L potential D

namespace PolynomialBase
variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)

theorem M_nonneg : 0 ≤ B.M := potential_upper_nonneg B.domain.1 B.bounds

def weight : Weight D := compactProbabilityWeight B.domain.2.1 B.domain.2.2.1 B.domain.1
  (exponentialWeight B.potential) (exponentialWeight_continuousOn B.continuous)
  (fun _ _ => Real.exp_pos _)

instance weight_probability : IsProbabilityMeasure B.weight.measure :=
  compactProbabilityWeight_isProbability _ _ _ _ _ _

def polynomial (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) : Weight D :=
  compactProbabilityWeight B.domain.2.1 B.domain.2.2.1 B.domain.1
    (polynomialWeight p B.potential) (polynomialWeight_continuousOn p B.continuous)
    (fun x hx => polynomialWeight_pos hp (B.bounds x hx).2 hMp B.M_nonneg)

instance polynomial_probability (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) :
    IsProbabilityMeasure (B.polynomial p hp hMp).measure :=
  compactProbabilityWeight_isProbability _ _ _ _ _ _

theorem polynomial_measure (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) :
    (B.polynomial p hp hMp).measure = (volume.restrict D).withDensity
      (fun x => ENNReal.ofReal (polynomialWeight p B.potential x /
        ∫ y in D, polynomialWeight p B.potential y)) :=
  compactProbabilityWeight_measure _ _ _ _ _ _

def relative (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) : Space k → ℝ≥0 :=
  B.weight.relativeDensity (B.polynomial p hp hMp)

theorem relative_measurable (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) :
    AEMeasurable (B.relative p hp hMp) B.weight.measure :=
  BoundedWeight.relativeDensity_measurable _ _

theorem relative_measure (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) :
    DensityPerturbation.measure (μ := B.weight.measure) (B.relative p hp hMp) =
      (B.polynomial p hp hMp).measure := BoundedWeight.relativeDensity_measure _ _

theorem relative_ratio (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) :
    (fun x => (B.relative p hp hMp x : ℝ)) =ᵐ[B.weight.measure]
      normalizedWeightRatio p D B.potential := by
  apply B.weight.absolutelyContinuous.ae_eq
  have he := compactProbabilityWeight_density B.domain.2.1 B.domain.2.2.1 B.domain.1
    (exponentialWeight B.potential) (exponentialWeight_continuousOn B.continuous)
    (fun _ _ => Real.exp_pos _)
  have hpw := compactProbabilityWeight_density B.domain.2.1 B.domain.2.2.1 B.domain.1
    (polynomialWeight p B.potential) (polynomialWeight_continuousOn p B.continuous)
    (fun x hx => polynomialWeight_pos hp (B.bounds x hx).2 hMp B.M_nonneg)
  filter_upwards [he, hpw] with x hx hy
  change ((B.polynomial p hp hMp).density x : ℝ) / (B.weight.density x : ℝ) = _
  exact congrArg₂ (fun a b : ℝ => a / b) hy hx

def densityError (p : ℕ) : ℝ := Real.exp (B.M ^ 2 / (p : ℝ)) - 1

theorem densityError_nonneg (p : ℕ) : 0 ≤ B.densityError p := by
  have h := Real.one_le_exp_iff.mpr (div_nonneg (sq_nonneg B.M) (Nat.cast_nonneg p))
  exact sub_nonneg.mpr h

theorem densityError_tendsto : Tendsto B.densityError atTop (𝓝 0) := by
  have h := ((Real.continuous_exp.tendsto 0).comp
    (tendsto_const_div_atTop_nhds_zero_nat (B.M ^ 2))).sub_const 1
  change Tendsto (fun p : ℕ => Real.exp (B.M ^ 2 / (p : ℝ)) - 1) atTop (𝓝 0)
  simpa only [Real.exp_zero, sub_self, Function.comp_def] using h

theorem relative_close (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) :
    ∀ᵐ x ∂B.weight.measure, |(B.relative p hp hMp x : ℝ) - 1| ≤ B.densityError p := by
  filter_upwards [B.relative_ratio p hp hMp,
    B.weight.absolutelyContinuous.ae_le (ae_restrict_mem B.domain.2.1.measurableSet)] with x hx hD
  rw [hx]
  exact normalized_weight_ratio_error B.domain.2.1 B.domain.2.2.1 B.domain.1 B.continuous
    B.bounds hp hMp (subset_closure hD)

def spectrum : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap B.weight)) :=
  convexSpectrum B.weight B.dimension B.domain.2.1 B.domain.2.2.1 B.domain.2.2.2 B.domain.1

def value : ℝ := Variational.formValue (scalarMap B.weight) B.spectrum 1

theorem value_pos : 0 < B.value := convexSpectrum_first_positive _ _ _ _ _ _

theorem weight_compact : IsCompactOperator (scalarMap B.weight) :=
  scalarMap_isCompactOperator B.weight B.domain.2.1 B.domain.2.2.1 B.domain.2.2.2

theorem weight_smooth : SmoothGraphDensity B.weight :=
  smoothGraphDensity_convex B.weight B.domain.2.1 B.domain.2.2.1 B.domain.2.2.2 B.domain.1

theorem polynomial_smooth (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ)) :
    SmoothGraphDensity (B.polynomial p hp hMp) :=
  smoothGraphDensity_convex _ B.domain.2.1 B.domain.2.2.1 B.domain.2.2.2 B.domain.1

end PolynomialBase
end HotSpots.Barrel
