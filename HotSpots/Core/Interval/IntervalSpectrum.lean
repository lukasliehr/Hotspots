import HotSpots.Core.Interval.IntervalEigenspaceDimension
import HotSpots.Core.Interval.FormGroundState
import HotSpots.Heat.Semigroup.FormHeat

/-! Actual compact spectra for the interval full and mixed form spaces. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Interval

open WeightedSobolev

def mixedInclusion {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) :
    mixedSpace hA W →L[ℝ] ScalarL2 W := subspaceScalarMap W (mixedSpace hA W)

def mixedSpectrum {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) :
    CompactSpectrum.OrderedData (Variational.resolvent
      (V := mixedSpace hA W) (H := ScalarL2 W) (mixedInclusion hA W)) := by
  apply Variational.compactSpectrum
  · exact mixed_inclusion_dense hA W
  · exact mixed_inclusion_compact hA W
  · exact scalarL2_not_finiteDimensional W (by decide) (domain_open A)
      (domain_bounded A) (domain_nonempty hA)

def mixedValue {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (n : ℕ) : ℝ :=
  Variational.formValue (V := mixedSpace hA W) (H := ScalarL2 W) (mixedInclusion hA W) (mixedSpectrum hA W) n

def mixedVector {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (n : ℕ) : mixedSpace hA W :=
  Variational.formVector (V := mixedSpace hA W) (H := ScalarL2 W) (mixedInclusion hA W) (mixedSpectrum hA W) n

theorem mixedVector_eigen {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (n : ℕ) :
    Variational.IsEigenfunction (mixedInclusion hA W) (mixedValue hA W n) (mixedVector hA W n) :=
  by
    unfold mixedValue mixedVector
    apply Variational.formVector_eigen

theorem mixed_ground_positive {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) :
    0 < mixedValue hA W 0 := by
  unfold mixedValue
  apply Variational.ground_positive_of_zero_excluded
  · exact subspaceScalarMap_norm_le_one W (mixedSpace hA W)
  · exact mixed_energy_zero_excluded hA W

theorem mixed_ground_lower_bound {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (u : mixedSpace hA W) :
    mixedValue hA W 0 * ‖scalarMap W u.val‖ ^ 2 ≤ energy W u.val u.val := by
  have h := Variational.energy_ge_ground (mixedInclusion hA W) (mixedSpectrum hA W)
    (subspaceScalarMap_injective W (mixedSpace hA W) (domain_open A)) u
  change mixedValue hA W 0 * ‖scalarMap W u.val‖ ^ 2 ≤
    Variational.energy (subspaceScalarMap W (mixedSpace hA W)) u u at h
  rw [subspace_variational_energy W (mixedSpace hA W) u u] at h
  exact h

def neumannSpectrum {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) :
    CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)) :=
  convexSpectrum W (by decide) (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA)

end HotSpots.Interval
