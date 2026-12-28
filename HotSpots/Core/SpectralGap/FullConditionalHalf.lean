import HotSpots.Core.SpectralGap.FullConditionalWeight
import HotSpots.Core.SpectralGap.EqualWeightMeasures
import HotSpots.Core.SpectralGap.CylinderMixedNormalization

/-! Identify the positive half of the actual symmetric weight before and after normalization. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open Cylinder WeightedSobolev

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)} (hA : 0 < A) (hε : 0 ≤ ε)
  (ho : IsOpen B) (a : Space n → ℝ) (hc : ContinuousOn a B)
  (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)

theorem positive_fullWeight_measure :
    (positiveWeight hA (fullWeight hA hε ho a hc ha hR)).measure =
      (jointWeight hA hε ho a hc ha hR).measure :=
  BoundedWeight.measure_eq_of_real_density _ _
    ((fullWeight_positive_density hA hε ho a hc ha hR).trans (jointWeight_density hA hε ho a hc ha hR).symm)

theorem normalized_positive_fullWeight_measure [IsFiniteMeasure (volume.restrict (domain A B))]
    (hμ : volume.restrict (domain A B) ≠ 0) :
    ((positiveWeight hA (fullWeight hA hε ho a hc ha hR)).normalize hμ).measure =
      ((jointWeight hA hε ho a hc ha hR).normalize hμ).measure :=
  BoundedWeight.normalize_measure_eq _ _ hμ (positive_fullWeight_measure hA hε ho a hc ha hR)

theorem positive_fullWeight_mixedValue (hb : Bornology.IsBounded B) (hv : Convex ℝ B) (hn : B.Nonempty)
    (i : ℕ) :
    mixedValue hA ho hb hv hn (positiveWeight hA (fullWeight hA hε ho a hc ha hR)) i =
      mixedValue hA ho hb hv hn (jointWeight hA hε ho a hc ha hR) i := by
  apply mixedValue_eq_of_density_mul hA ho hb hv hn _ _ (c := 1) (by norm_num) (i := i)
  simpa only [one_mul] using
    (fullWeight_positive_density hA hε ho a hc ha hR).trans (jointWeight_density hA hε ho a hc ha hR).symm

theorem normalized_positive_fullWeight_mixedValue (hb : Bornology.IsBounded B) (hv : Convex ℝ B)
    (hn : B.Nonempty) [IsFiniteMeasure (volume.restrict (domain A B))]
    (hμ : volume.restrict (domain A B) ≠ 0) (i : ℕ) :
    mixedValue hA ho hb hv hn ((positiveWeight hA (fullWeight hA hε ho a hc ha hR)).normalize hμ) i =
      mixedValue hA ho hb hv hn (jointWeight hA hε ho a hc ha hR) i :=
  (mixedValue_normalize hA ho hb hv hn _ hμ i).trans
    (positive_fullWeight_mixedValue hA hε ho a hc ha hR hb hv hn i)

end HotSpots.ConditionalKernel
