import HotSpots.Core.Interval.IntervalWeightedEvaluation
import HotSpots.Core.Interval.IntervalSpectralRealization
import HotSpots.Core.Interval.FormHeatLift
import HotSpots.Core.Interval.IntervalWeightChange

/-! The actual mixed spectral heat has a continuous representative at
positive time, with an explicit L2-to-pointwise smoothing bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Interval

open WeightedSobolev

def mixedHeatLift {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) : mixedSpace hA W := by
  apply Variational.heatLift (V := mixedSpace hA W) (H := ScalarL2 W)
    (mixedInclusion hA W) (mixedSpectrum hA W) ?_ ?_ t ht f
  · exact subspaceScalarMap_norm_le_one W (mixedSpace hA W)
  · exact subspaceScalarMap_injective W (mixedSpace hA W) (domain_open A)

theorem mixedHeatLift_scalar {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    scalarMap W (mixedHeatLift hA W t ht f).val = mixedHeat hA W t f := by
  change mixedInclusion hA W (mixedHeatLift hA W t ht f) = mixedHeat hA W t f
  unfold mixedHeatLift mixedHeat
  apply Variational.heatLift_scalar (V := mixedSpace hA W) (H := ScalarL2 W)

def mixedHeatValue {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) : ℝ → ℝ :=
  weightedRepresentative hA W (mixedHeatLift hA W t ht f).val

theorem mixedHeatValue_continuous {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    ContinuousOn (mixedHeatValue hA W t ht f) (Icc 0 A) :=
  weightedRepresentative_continuous hA W _

theorem mixedHeatValue_ae {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    mixedHeatValue hA W t ht f =ᵐ[volume.restrict (Ioo 0 A)]
      (mixedHeat hA W t f ∘ RealLine.point) := by
  have h := weightedRepresentative_ae hA W (mixedHeatLift hA W t ht f).val
  rw [mixedHeatLift_scalar] at h
  exact h

def smoothingConstant (A c : ℝ) (t : ℝ≥0) : ℝ :=
  (((Real.sqrt A)⁻¹ + Real.sqrt A) * (Real.sqrt c)⁻¹) *
    Real.sqrt (1 + (2 * Real.exp 1 * (t : ℝ))⁻¹)

theorem mixedHeatValue_norm_le {A c : ℝ} (hA : 0 < A) (W : Weight (domain A)) (hc : 0 < c)
    (hd : ∀ᵐ y ∂volume.restrict (domain A), c ≤ (W.density y : ℝ))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖mixedHeatValue hA W t ht f x‖ ≤ smoothingConstant A c t * ‖f‖ := by
  have hl : ‖(mixedHeatLift hA W t ht f).val‖ ≤
      Real.sqrt (1 + (2 * Real.exp 1 * (t : ℝ))⁻¹) * ‖f‖ := by
    change ‖mixedHeatLift hA W t ht f‖ ≤ _
    unfold mixedHeatLift
    apply Variational.heatLift_norm_le
  calc
    _ ≤ (((Real.sqrt A)⁻¹ + Real.sqrt A) * (Real.sqrt c)⁻¹) * ‖(mixedHeatLift hA W t ht f).val‖ :=
      weightedRepresentative_norm_le hA W hc hd _ hx
    _ ≤ (((Real.sqrt A)⁻¹ + Real.sqrt A) * (Real.sqrt c)⁻¹) *
        (Real.sqrt (1 + (2 * Real.exp 1 * (t : ℝ))⁻¹) * ‖f‖) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by unfold smoothingConstant; ring

theorem mixedHeatLift_add {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f g : ScalarL2 W) :
    mixedHeatLift hA W t ht (f + g) = mixedHeatLift hA W t ht f + mixedHeatLift hA W t ht g := by
  apply mixedInclusion_injective hA W
  rw [map_add]
  change scalarMap W (mixedHeatLift hA W t ht (f + g)).val =
    scalarMap W (mixedHeatLift hA W t ht f).val + scalarMap W (mixedHeatLift hA W t ht g).val
  rw [mixedHeatLift_scalar, mixedHeatLift_scalar, mixedHeatLift_scalar, map_add]

theorem mixedHeatLift_smul {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (r : ℝ) (f : ScalarL2 W) :
    mixedHeatLift hA W t ht (r • f) = r • mixedHeatLift hA W t ht f := by
  apply mixedInclusion_injective hA W
  rw [map_smul]
  change scalarMap W (mixedHeatLift hA W t ht (r • f)).val =
    r • scalarMap W (mixedHeatLift hA W t ht f).val
  rw [mixedHeatLift_scalar, mixedHeatLift_scalar, map_smul]

theorem mixedHeatValue_semigroup {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t u : ℝ≥0) (ht : 0 < t) (htu : 0 < t + u) (f : ScalarL2 W) :
    mixedHeatValue hA W (t + u) htu f = mixedHeatValue hA W t ht (mixedHeat hA W u f) := by
  have hl : mixedHeatLift hA W (t + u) htu f = mixedHeatLift hA W t ht (mixedHeat hA W u f) := by
    apply mixedInclusion_injective hA W
    change scalarMap W (mixedHeatLift hA W (t + u) htu f).val =
      scalarMap W (mixedHeatLift hA W t ht (mixedHeat hA W u f)).val
    rw [mixedHeatLift_scalar, mixedHeatLift_scalar, mixedHeat_add]
    rfl
  unfold mixedHeatValue
  rw [hl]

theorem mixedHeatValue_add {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f g : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    mixedHeatValue hA W t ht (f + g) x = mixedHeatValue hA W t ht f x + mixedHeatValue hA W t ht g x := by
  unfold mixedHeatValue
  rw [mixedHeatLift_add]
  exact weightedRepresentative_add hA W _ _ hx

theorem mixedHeatValue_smul {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (r : ℝ) (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    mixedHeatValue hA W t ht (r • f) x = r * mixedHeatValue hA W t ht f x := by
  unfold mixedHeatValue
  rw [mixedHeatLift_smul]
  exact weightedRepresentative_smul hA W r _ hx

end HotSpots.Interval
