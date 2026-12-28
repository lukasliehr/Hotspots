import HotSpots.Core.Normalization.IntervalEndpointMean
import HotSpots.Core.Interval.IntervalProbabilityGround

/-! The actual interval probability weight supplies a uniform endpoint-to-mean estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.IntervalPerturbation
open RealLine

def realProbability {A : ℝ} (hA : 0 < A) (a ε : ℝ) : Measure ℝ :=
  Measure.map RealLine.coordinate (probabilityWeight hA a ε).measure

instance realProbability_isProbability {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    IsProbabilityMeasure (realProbability hA a ε) :=
  Measure.isProbabilityMeasure_map RealLine.coordinate.continuous.aemeasurable

theorem realProbability_integral {A : ℝ} (hA : 0 < A) (a ε : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂realProbability hA a ε) =
      ∫ x, f (RealLine.coordinate x) ∂(probabilityWeight hA a ε).measure :=
  integral_map_equiv RealLine.coordinate.toHomeomorph.toMeasurableEquiv f

theorem realProbability_density_integral {A : ℝ} (hA : 0 < A) (a ε : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂realProbability hA a ε) = ∫ x in Ioo 0 A, probabilityDensity hA a ε x * f x := by
  rw [realProbability_integral, probabilityWeight_integral_ambient]
  simp only [RealLine.coordinate_point]

theorem probabilityDensity_lower {A a ε ε₀ : ℝ} (hA : 0 < A) (ha : 0 ≤ a)
    (hε : ε ∈ Icc 0 ε₀) {x : ℝ} (hx : x ∈ Icc 0 A) :
    Real.exp (-a * A - ε₀ * A ^ 2) / A ≤ probabilityDensity hA a ε x := by
  have hm := (boundedDensity hA a ε).mass_real_pos (domain_measure_ne_zero hA)
  calc
    _ ≤ density a ε x / A := div_le_div_of_nonneg_right (density_lower ha hε hx) hA.le
    _ ≤ density a ε x / (boundedDensity hA a ε).measure.real univ :=
      div_le_div_of_nonneg_left (density_pos a ε x).le hm (boundedDensity_mass_le hA ha hε.1)
    _ = _ := by unfold probabilityDensity normalizingFactor; ring

theorem realProbability_interval_mass {A l r : ℝ} (hA : 0 < A) (a ε : ℝ)
    (hJ : Ioo l r ⊆ Ioo 0 A) :
    (realProbability hA a ε).real (Ioo l r) = ∫ x in Ioo l r, probabilityDensity hA a ε x := by
  have hmass : (realProbability hA a ε).real (Ioo l r) =
      ∫ x, (Ioo l r).indicator (fun _ => (1 : ℝ)) x ∂realProbability hA a ε := by
    rw [integral_indicator measurableSet_Ioo, integral_const]
    simp only [measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  rw [hmass, realProbability_density_integral]
  have he : (fun x => probabilityDensity hA a ε x * (Ioo l r).indicator (fun _ => (1 : ℝ)) x) =
      (Ioo l r).indicator (probabilityDensity hA a ε) := by
    funext x
    by_cases hx : x ∈ Ioo l r <;> simp [hx]
  rw [he, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hJ]

theorem realProbability_endpoint_mass {A a ε ε₀ η : ℝ} (hA : 0 < A) (ha : 0 ≤ a)
    (hε : ε ∈ Icc 0 ε₀) (hη : 0 < η) (hηA : η ≤ A) :
    (Real.exp (-a * A - ε₀ * A ^ 2) / A) * η ≤
      (realProbability hA a ε).real (Icc (A - η) A) := by
  let m := Real.exp (-a * A - ε₀ * A ^ 2) / A
  have hJ : Ioo (A - η) A ⊆ Ioo 0 A := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hi : (∫ _x in Ioo (A - η) A, m) ≤ ∫ x in Ioo (A - η) A, probabilityDensity hA a ε x := by
    apply integral_mono_ae
      ((continuous_const : Continuous (fun _ : ℝ => m)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((probabilityDensity_continuous hA a ε).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact probabilityDensity_lower hA ha hε (Ioo_subset_Icc_self (hJ hx))
  have hval : (∫ _x in Ioo (A - η) A, m) = m * η := by
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, Real.volume_real_Ioo,
      sub_sub_cancel, max_eq_left hη.le, mul_comm]
  rw [hval, ← realProbability_interval_mass hA a ε hJ] at hi
  exact hi.trans (measureReal_mono Ioo_subset_Icc_self)

theorem endpoint_le_probability_mean {A a ε ε₀ η : ℝ} (hA : 0 < A) (ha : 0 ≤ a)
    (hε : ε ∈ Icc 0 ε₀) {f : ℝ → ℝ} (hf : Integrable f (realProbability hA a ε))
    (hf0 : ∀ᵐ x ∂realProbability hA a ε, 0 ≤ f x) {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Icc 0 A)) (hη : 0 < η) (hηA : η ≤ A) :
    f A ≤ (∫ x, f (RealLine.coordinate x) ∂(probabilityWeight hA a ε).measure) /
      ((Real.exp (-a * A - ε₀ * A ^ 2) / A) * η) + (L : ℝ) * η := by
  have hh := Interval.endpoint_le_weighted_mean (realProbability hA a ε) hf hf0 hL hη hηA
    (by positivity : 0 < Real.exp (-a * A - ε₀ * A ^ 2) / A)
    (realProbability_endpoint_mass hA ha hε hη hηA)
  rwa [realProbability_integral] at hh

end HotSpots.IntervalPerturbation
