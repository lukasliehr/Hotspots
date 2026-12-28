import HotSpots.Core.Interval.IntervalProbabilityWeight
import HotSpots.Core.Interval.IntervalProjectionFormula
import HotSpots.Core.Interval.IntervalPerturbedGround

/-! The explicit ground projection for the actual probability weights,
using the already constructed positive ground normalized at the right endpoint. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.IntervalPerturbation

open HotSpots.Interval RealLine

def normalizingFactor {A : ℝ} (hA : 0 < A) (a ε : ℝ) : ℝ :=
  ((boundedDensity hA a ε).measure.real univ)⁻¹

theorem normalizingFactor_pos {A : ℝ} (hA : 0 < A) (a ε : ℝ) : 0 < normalizingFactor hA a ε :=
  inv_pos.mpr ((boundedDensity hA a ε).mass_real_pos (domain_measure_ne_zero hA))

def probabilityDensity {A : ℝ} (hA : 0 < A) (a ε : ℝ) (t : ℝ) : ℝ :=
  normalizingFactor hA a ε * density a ε t

theorem probabilityDensity_continuous {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    Continuous (probabilityDensity hA a ε) :=
  continuous_const.mul (density_smooth a ε).continuous

theorem probabilityDensity_pos {A : ℝ} (hA : 0 < A) (a ε t : ℝ) : 0 < probabilityDensity hA a ε t :=
  mul_pos (normalizingFactor_pos hA a ε) (density_pos a ε t)

theorem boundedDensity_integral_ambient {A : ℝ} (hA : 0 < A) (a ε : ℝ) (F : Space 1 → ℝ) :
    (∫ x, F x ∂(boundedDensity hA a ε).measure) = ∫ t in Ioo 0 A, density a ε t * F (point t) :=
  continuousWeight_integral_ambient hA (density a ε) (density_smooth a ε).continuous.continuousOn
    (fun t _ => density_pos a ε t) F

theorem probabilityWeight_integral_ambient {A : ℝ} (hA : 0 < A) (a ε : ℝ) (F : Space 1 → ℝ) :
    (∫ x, F x ∂(probabilityWeight hA a ε).measure) =
      ∫ t in Ioo 0 A, probabilityDensity hA a ε t * F (point t) := by
  calc
    _ = normalizingFactor hA a ε * ∫ x, F x ∂(boundedDensity hA a ε).measure := by
      unfold probabilityWeight normalizingFactor
      rw [BoundedWeight.measure_normalize, integral_smul_measure, ENNReal.toReal_inv]
      rfl
    _ = _ := by
      rw [boundedDensity_integral_ambient, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      unfold probabilityDensity
      ring

theorem ground_zeroLeft {A : ℝ} (hA : 0 < A) (a ε : ℝ) : ZeroLeft A (ground hA a ε).value :=
  ⟨(ground hA a ε).value, by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using
      ((ground hA a ε).smooth.of_le (by norm_num) : ContDiffOn ℝ 1 (ground hA a ε).value (Icc 0 A)),
    EventuallyEq.rfl, (ground hA a ε).left_zero⟩

theorem probability_ground_weak {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    MixedEquation A (HotSpots.Interval.mixedValue hA (probabilityWeight hA a ε) 0)
      (probabilityDensity hA a ε) (ground hA a ε).value (derivWithin (ground hA a ε).value (Icc 0 A)) := by
  rw [probabilityWeight_mixedValue]
  exact (ground hA a ε).weak_equation.scale_weight (normalizingFactor hA a ε)

theorem probability_ground_norm_pos {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    0 < ∫ t in Ioo 0 A, probabilityDensity hA a ε t * ((ground hA a ε).value t) ^ 2 := by
  apply continuous_weighted_square_pos hA (probabilityDensity_continuous hA a ε).continuousOn
    (fun t _ => probabilityDensity_pos hA a ε t) (ground hA a ε).smooth.continuousOn
  exact ⟨A, ⟨hA.le, le_rfl⟩, by rw [(ground hA a ε).normalized]; norm_num⟩

theorem probability_ground_projection {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (f : WeightedSobolev.ScalarL2 (probabilityWeight hA a ε)) {x : ℝ} (hx : x ∈ Icc 0 A) :
    mixedProjectionValue hA (probabilityWeight hA a ε) f x =
      (ground hA a ε).value x *
        ((∫ t in Ioo 0 A, probabilityDensity hA a ε t * f (point t) * (ground hA a ε).value t) /
          (∫ t in Ioo 0 A, probabilityDensity hA a ε t * ((ground hA a ε).value t) ^ 2)) := by
  apply mixedProjectionValue_of_real_ground hA _ (probabilityDensity hA a ε)
    (probabilityWeight_integral_ambient hA a ε) _ (ground hA a ε).weak_pair (ground_zeroLeft hA a ε)
    (probability_ground_weak hA a ε) (probability_ground_norm_pos hA a ε)
    (ground hA a ε).smooth.continuousOn f hx
  rw [probabilityWeight_mixedValue, probabilityWeight_mixedValue]
  exact mixedValue_strictMono hA a ε (by decide : 0 < 1)

end HotSpots.IntervalPerturbation
