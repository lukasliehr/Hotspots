import HotSpots.Core.Interval.IntervalQuadraticWeight
import HotSpots.Core.Interval.NormalizedDensityBound

/-! Probability-normalized exponential-quadratic interval weights, with
uniform positive lower density and unchanged ordered eigenvalues. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.IntervalPerturbation

open HotSpots.Interval RealLine

theorem domain_measure_ne_zero {A : ℝ} (hA : 0 < A) : volume.restrict (domain A) ≠ 0 :=
  open_domain_measure_ne_zero (domain_open A) (domain_nonempty hA)

def probabilityWeight {A : ℝ} (hA : 0 < A) (a ε : ℝ) : WeightedSobolev.Weight (domain A) :=
  (boundedDensity hA a ε).normalize (domain_measure_ne_zero hA)

instance probabilityWeight_isProbability {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    IsProbabilityMeasure (probabilityWeight hA a ε).measure :=
  BoundedWeight.probabilityMeasure_normalize _ _

theorem density_le_one {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) :
    density a ε x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hax := mul_nonneg ha hx
  have hex := mul_nonneg hε (sq_nonneg x)
  change -a * x - ε * x ^ 2 ≤ 0
  nlinarith

theorem density_lower {A a ε ε₀ : ℝ} (ha : 0 ≤ a) (hε : ε ∈ Icc 0 ε₀)
    {x : ℝ} (hx : x ∈ Icc 0 A) : Real.exp (-a * A - ε₀ * A ^ 2) ≤ density a ε x := by
  apply Real.exp_le_exp.mpr
  have hsq : x ^ 2 ≤ A ^ 2 := (sq_le_sq₀ hx.1 (hx.1.trans hx.2)).mpr hx.2
  have hax := mul_le_mul_of_nonneg_left hx.2 ha
  have hex := mul_le_mul hε.2 hsq (sq_nonneg x) (hε.1.trans hε.2)
  nlinarith

theorem boundedDensity_mass_le {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    (boundedDensity hA a ε).measure.real univ ≤ A := by
  have hmass : (boundedDensity hA a ε).measure.real univ = ∫ t in Ioo 0 A, density a ε t := by
    calc
      _ = ∫ _x : Space 1, (1 : ℝ) ∂(boundedDensity hA a ε).measure := by simp
      _ = _ := by
        unfold boundedDensity
        rw [continuousWeight_integral_ambient hA (density a ε)
          (density_smooth a ε).continuous.continuousOn (fun x _ => density_pos a ε x)]
        simp only [mul_one]
  rw [hmass]
  calc
    _ ≤ ∫ _t in Ioo 0 A, (1 : ℝ) := by
      apply integral_mono_ae
        ((density_smooth a ε).continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (integrable_const 1)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact density_le_one ha hε ht.1.le
    _ = A := by simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hA.le]

theorem probabilityWeight_density_lower {A a ε ε₀ : ℝ} (hA : 0 < A) (ha : 0 ≤ a)
    (hε : ε ∈ Icc 0 ε₀) :
    ∀ᵐ y ∂volume.restrict (domain A),
      Real.exp (-a * A - ε₀ * A ^ 2) / A ≤ ((probabilityWeight hA a ε).density y : ℝ) := by
  apply BoundedWeight.normalize_density_lower _ (domain_measure_ne_zero hA) (Real.exp_pos _).le hA
  · filter_upwards [continuousWeight_density hA (density a ε)
      (density_smooth a ε).continuous.continuousOn (fun x _ => density_pos a ε x),
      ae_restrict_mem (domain_open A).measurableSet] with y hy hyI
    change ((boundedDensity hA a ε).density y : ℝ) = density a ε (coordinate y) at hy
    rw [hy]
    exact density_lower ha hε (Ioo_subset_Icc_self hyI)
  · exact boundedDensity_mass_le hA ha hε.1

theorem probabilityWeight_mixedValue {A : ℝ} (hA : 0 < A) (a ε : ℝ) (n : ℕ) :
    HotSpots.Interval.mixedValue hA (probabilityWeight hA a ε) n = mixedValue hA a ε n :=
  mixedValue_normalize hA _ _ n

theorem probabilityWeight_neumannValue {A : ℝ} (hA : 0 < A) (a ε : ℝ) (n : ℕ) :
    HotSpots.Interval.neumannValue hA (probabilityWeight hA a ε) n = neumannValue hA a ε n :=
  neumannValue_normalize hA _ _ n

end HotSpots.IntervalPerturbation
