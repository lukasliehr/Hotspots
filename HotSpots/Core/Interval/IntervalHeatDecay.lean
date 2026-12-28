import HotSpots.Core.Interval.IntervalHeatSmoothing
import HotSpots.Core.Interval.SpectralHeatDecay

/-! Ground projection and spectral decay for the actual continuous mixed
heat representative on the closed interval. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Interval

open WeightedSobolev

def mixedProjection {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (f : ScalarL2 W) : ScalarL2 W :=
  Spectral.groundProjection (mixedSpectrum hA W).basis f

def mixedProjectionLift {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (f : ScalarL2 W) : mixedSpace hA W :=
  inner ℝ f ((mixedSpectrum hA W).basis 0) • mixedVector hA W 0

theorem mixedVector_scalar {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (n : ℕ) :
    scalarMap W (mixedVector hA W n).val = (mixedSpectrum hA W).basis n := by
  change mixedInclusion hA W (mixedVector hA W n) = _
  unfold mixedVector
  apply Variational.formVector_scalar (V := mixedSpace hA W) (H := ScalarL2 W)

theorem mixedProjectionLift_scalar {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (f : ScalarL2 W) :
    scalarMap W (mixedProjectionLift hA W f).val = mixedProjection hA W f := by
  change scalarMap W (inner ℝ f ((mixedSpectrum hA W).basis 0) • (mixedVector hA W 0).val) = _
  rw [map_smul, mixedVector_scalar]
  rfl

def mixedProjectionValue {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (f : ScalarL2 W) : ℝ → ℝ :=
  weightedRepresentative hA W (mixedProjectionLift hA W f).val

theorem mixedHeat_norm_le_ground {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (f : ScalarL2 W) :
    ‖mixedHeat hA W t f‖ ≤ Spectral.heatFactor (mixedValue hA W 0) t * ‖f‖ := by
  unfold mixedHeat Variational.heatOperator mixedValue
  apply Spectral.heat_norm_le_of_lower_bound
  intro n
  exact Variational.formValue_monotone _ _ (Nat.zero_le n)

theorem mixedHeat_complement_norm_le {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (f : ScalarL2 W) :
    ‖mixedHeat hA W t (f - mixedProjection hA W f)‖ ≤ Spectral.heatFactor (mixedValue hA W 1) t * ‖f‖ := by
  unfold mixedHeat Variational.heatOperator mixedProjection mixedValue
  apply Spectral.heat_complement_norm_le
  exact Variational.formValue_monotone _ _

theorem mixedHeat_projection {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (f : ScalarL2 W) :
    mixedHeat hA W t (mixedProjection hA W f) =
      Spectral.heatFactor (mixedValue hA W 0) t • mixedProjection hA W f := by
  unfold mixedHeat Variational.heatOperator mixedProjection mixedValue
  apply Spectral.heat_groundProjection

theorem mixedHeatValue_projection {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    mixedHeatValue hA W t ht (mixedProjection hA W f) x =
      Spectral.heatFactor (mixedValue hA W 0) t * mixedProjectionValue hA W f x := by
  have hl : mixedHeatLift hA W t ht (mixedProjection hA W f) =
      Spectral.heatFactor (mixedValue hA W 0) t • mixedProjectionLift hA W f := by
    apply mixedInclusion_injective hA W
    rw [map_smul]
    change scalarMap W (mixedHeatLift hA W t ht (mixedProjection hA W f)).val =
      Spectral.heatFactor (mixedValue hA W 0) t • scalarMap W (mixedProjectionLift hA W f).val
    rw [mixedHeatLift_scalar, mixedProjectionLift_scalar, mixedHeat_projection]
  unfold mixedHeatValue mixedProjectionValue
  rw [hl]
  exact weightedRepresentative_smul hA W _ _ hx

theorem mixedHeatValue_complement {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    mixedHeatValue hA W t ht (f - mixedProjection hA W f) x =
      mixedHeatValue hA W t ht f x - Spectral.heatFactor (mixedValue hA W 0) t * mixedProjectionValue hA W f x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (mixedProjection hA W f),
    mixedHeatValue_add hA W t ht _ _ hx, mixedHeatValue_smul hA W t ht _ _ hx,
    mixedHeatValue_projection hA W t ht f hx]
  ring

theorem smoothingConstant_nonneg (A c : ℝ) (t : ℝ≥0) : 0 ≤ smoothingConstant A c t := by
  unfold smoothingConstant
  positivity

theorem mixedHeatValue_decay {A c : ℝ} (hA : 0 < A) (W : Weight (domain A)) (hc : 0 < c)
    (hd : ∀ᵐ y ∂volume.restrict (domain A), c ≤ (W.density y : ℝ))
    (s : ℝ≥0) (hs : 0 < 1 + s) (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖mixedHeatValue hA W (1 + s) hs f x‖ ≤
      smoothingConstant A c 1 * Spectral.heatFactor (mixedValue hA W 0) s * ‖f‖ := by
  rw [mixedHeatValue_semigroup hA W 1 s (by norm_num) hs f]
  apply (mixedHeatValue_norm_le hA W hc hd 1 (by norm_num) _ hx).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mixedHeat_norm_le_ground hA W s f)
    (smoothingConstant_nonneg A c 1)

theorem mixedHeatValue_complement_decay {A c : ℝ} (hA : 0 < A) (W : Weight (domain A)) (hc : 0 < c)
    (hd : ∀ᵐ y ∂volume.restrict (domain A), c ≤ (W.density y : ℝ))
    (s : ℝ≥0) (hs : 0 < 1 + s) (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖mixedHeatValue hA W (1 + s) hs f x - Spectral.heatFactor (mixedValue hA W 0) (1 + s) *
      mixedProjectionValue hA W f x‖ ≤
      smoothingConstant A c 1 * Spectral.heatFactor (mixedValue hA W 1) s * ‖f‖ := by
  rw [← mixedHeatValue_complement hA W (1 + s) hs f hx,
    mixedHeatValue_semigroup hA W 1 s (by norm_num) hs _]
  apply (mixedHeatValue_norm_le hA W hc hd 1 (by norm_num) _ hx).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mixedHeat_complement_norm_le hA W s f)
    (smoothingConstant_nonneg A c 1)

end HotSpots.Interval
