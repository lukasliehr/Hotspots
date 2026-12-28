import HotSpots.Spectrum.Forms.CylinderMixedTruncation
import HotSpots.Core.Interval.FormGroundState
import HotSpots.Heat.Semigroup.FormHeat

/-! The mixed cylinder spectrum and heat operators, instantiated from the
proved trace kernel and its compact inclusion. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

def mixedSpectrum : CompactSpectrum.OrderedData
    (Variational.resolvent (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W)) := by
  apply Variational.compactSpectrum (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (mixedInclusion hA ho hb hc hn W)
  · exact mixed_inclusion_dense hA ho hb hc hn W
  · exact mixed_inclusion_compact hA ho hb hc hn W
  · exact scalarL2_not_finiteDimensional (d := n + 1) (K := domain A B) W (Nat.succ_pos n) (domain_open ho)
      (domain_bounded hb) (domain_nonempty hA hn)

def mixedValue (j : ℕ) : ℝ :=
  Variational.formValue (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W) j

def mixedVector (j : ℕ) : mixedSpace hA ho hb hc hn W :=
  Variational.formVector (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W) j

theorem mixedVector_eigen (j : ℕ) : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) (mixedInclusion hA ho hb hc hn W)
    (mixedValue hA ho hb hc hn W j) (mixedVector hA ho hb hc hn W j) :=
  Variational.formVector_eigen (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ _

theorem mixedVector_scalar (j : ℕ) :
    mixedInclusion hA ho hb hc hn W (mixedVector hA ho hb hc hn W j) = (mixedSpectrum hA ho hb hc hn W).basis j :=
  Variational.formVector_scalar (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ _

theorem mixed_ground_positive : 0 < mixedValue hA ho hb hc hn W 0 :=
  Variational.ground_positive_of_zero_excluded (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ (mixed_inclusion_norm_le_one hA ho hb hc hn W)
    (mixed_energy_zero_excluded hA ho hb hc hn W)

theorem mixed_ground_lower_bound (u : mixedSpace hA ho hb hc hn W) :
    mixedValue hA ho hb hc hn W 0 * ‖scalarMap W u.val‖ ^ 2 ≤ energy W u.val u.val := by
  have h := Variational.energy_ge_ground (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W)
    (mixed_inclusion_injective hA ho hb hc hn W) u
  change mixedValue hA ho hb hc hn W 0 * ‖scalarMap W u.val‖ ^ 2 ≤
    Variational.energy (mixedInclusion hA ho hb hc hn W) u u at h
  rw [mixed_variational_energy hA ho hb hc hn W u u] at h
  exact h

theorem mixedValue_monotone : Monotone (mixedValue hA ho hb hc hn W) :=
  Variational.formValue_monotone (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _

theorem mixedValue_tendsto_atTop : Tendsto (mixedValue hA ho hb hc hn W) atTop atTop :=
  Variational.formValue_tendsto_atTop (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _

theorem mixed_eigenvalue_index {μ : ℝ} {u : mixedSpace hA ho hb hc hn W}
    (hu : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) (mixedInclusion hA ho hb hc hn W) μ u) :
    ∃ j, mixedValue hA ho hb hc hn W j = μ :=
  Variational.eigenvalue_index (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ hu

theorem mixed_minmax (j : ℕ) :
    mixedValue hA ho hb hc hn W j =
      sInf ((fun S : Submodule ℝ (mixedSpace hA ho hb hc hn W) =>
        sSup (Variational.rayleighValues (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) (mixedInclusion hA ho hb hc hn W) S)) ''
          {S | Module.finrank ℝ S = j + 1}) := by
  unfold mixedValue
  apply Variational.minmax (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
  exact mixed_inclusion_injective hA ho hb hc hn W

theorem mixed_energy_series (u : mixedSpace hA ho hb hc hn W) :
    HasSum (fun j => mixedValue hA ho hb hc hn W j *
      (inner ℝ (scalarMap W u.val) ((mixedSpectrum hA ho hb hc hn W).basis j)) ^ 2)
      (energy W u.val u.val) := by
  have h := Variational.energy_series (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W)
    (mixed_inclusion_injective hA ho hb hc hn W) u
  change HasSum (fun j => mixedValue hA ho hb hc hn W j *
    (inner ℝ (scalarMap W u.val) ((mixedSpectrum hA ho hb hc hn W).basis j)) ^ 2)
    (Variational.energy (mixedInclusion hA ho hb hc hn W) u u) at h
  rw [mixed_variational_energy hA ho hb hc hn W u u] at h
  exact h

theorem mixed_form_domain_iff (f : ScalarL2 W) :
    f ∈ Set.range (mixedInclusion hA ho hb hc hn W) ↔
      Summable (fun j => (1 + mixedValue hA ho hb hc hn W j) *
        (inner ℝ f ((mixedSpectrum hA ho hb hc hn W).basis j)) ^ 2) :=
  Variational.form_domain_iff (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ (mixed_inclusion_injective hA ho hb hc hn W) f

def mixedHeat (t : ℝ≥0) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.heatOperator (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W)
    (mixed_inclusion_norm_le_one hA ho hb hc hn W) t

end HotSpots.Cylinder
