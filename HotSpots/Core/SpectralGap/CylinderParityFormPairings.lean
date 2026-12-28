import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensionPairings
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Pairing identities expressed with the actual full and mixed variational
form inclusions. These provide the concrete hypotheses for eigenfunction transport. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

include hsym in
theorem weightedEvenExtension_form_inner (x y : graph (positiveWeight hA W)) :
    inner ℝ (scalarMap W ((weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W) x)) (scalarMap W ((weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W) y)) =
      2 * inner ℝ ((scalarMap (positiveWeight hA W)) x) ((scalarMap (positiveWeight hA W)) y) := weightedEvenExtension_scalar_inner hA ho hb hc hn W hsym x y

include hsym in
theorem weightedEvenExtension_form_energy (x y : graph (positiveWeight hA W)) :
    Variational.energy (scalarMap W) ((weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W) x) ((weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W) y) =
      2 * Variational.energy (scalarMap (positiveWeight hA W)) x y := by
  rw [variational_energy, variational_energy (positiveWeight hA W)]
  exact weightedEvenExtension_energy hA ho hb hc hn W hsym x y

include hsym in
theorem weightedOddExtension_form_inner (x y : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    inner ℝ (scalarMap W ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) x)) (scalarMap W ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) y)) =
      2 * inner ℝ ((mixedInclusion hA ho hb hc hn (positiveWeight hA W)) x) ((mixedInclusion hA ho hb hc hn (positiveWeight hA W)) y) := weightedOddExtension_scalar_inner hA ho hb hc hn W hsym x y

include hsym in
theorem weightedOddExtension_form_energy (x y : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    Variational.energy (scalarMap W) ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) x) ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) y) =
      2 * Variational.energy (mixedInclusion hA ho hb hc hn (positiveWeight hA W)) x y := by
  calc
    _ = energy W ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) x) ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) y) := variational_energy W _ _
    _ = 2 * energy (positiveWeight hA W) x.val y.val := by
      exact weightedOddExtension_energy hA ho hb hc hn W hsym x y
    _ = 2 * Variational.energy (mixedInclusion hA ho hb hc hn (positiveWeight hA W)) x y :=
      congrArg (fun r : ℝ => 2 * r) (mixed_variational_energy hA ho hb hc hn (positiveWeight hA W) x y).symm

variable [IsFiniteMeasure (volume.restrict (slab (-A) A B))]
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)


include hsym in
theorem normalizedEvenExtension_form_inner (x y : graph ((positiveWeight hA W).normalize hhalf)) :
    inner ℝ (scalarMap (W.normalize hfull) ((weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) x)) (scalarMap (W.normalize hfull) ((weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) y)) =
      1 * inner ℝ ((scalarMap ((positiveWeight hA W).normalize hhalf)) x) ((scalarMap ((positiveWeight hA W).normalize hhalf)) y) := by simpa only [one_mul] using normalizedEvenExtension_scalar_inner hA ho hb hc hn W hsym hfull hhalf x y

include hsym in
theorem normalizedEvenExtension_form_energy (x y : graph ((positiveWeight hA W).normalize hhalf)) :
    Variational.energy (scalarMap (W.normalize hfull)) ((weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) x) ((weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) y) =
      1 * Variational.energy (scalarMap ((positiveWeight hA W).normalize hhalf)) x y := by
  rw [variational_energy, variational_energy ((positiveWeight hA W).normalize hhalf)]
  exact by simpa only [one_mul] using normalizedEvenExtension_energy hA ho hb hc hn W hsym hfull hhalf x y

include hsym in
theorem normalizedOddExtension_form_inner (x y : mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) :
    inner ℝ (scalarMap (W.normalize hfull) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) x)) (scalarMap (W.normalize hfull) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) y)) =
      1 * inner ℝ ((mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) x) ((mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) y) := by
  simp only [one_mul]
  exact normalizedOddExtension_scalar_inner hA ho hb hc hn W hsym hfull hhalf x y

include hsym in
theorem normalizedOddExtension_form_energy (x y : mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) :
    Variational.energy (scalarMap (W.normalize hfull)) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) x) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) y) =
      1 * Variational.energy (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) x y := by
  calc
    _ = energy (W.normalize hfull) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) x) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) y) := variational_energy (W.normalize hfull) _ _
    _ = 1 * energy ((positiveWeight hA W).normalize hhalf) x.val y.val := by
      simp only [one_mul]
      exact normalizedOddExtension_energy hA ho hb hc hn W hsym hfull hhalf x y
    _ = 1 * Variational.energy (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) x y :=
      congrArg (fun r : ℝ => 1 * r) (mixed_variational_energy hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) x y).symm

end HotSpots.Cylinder
