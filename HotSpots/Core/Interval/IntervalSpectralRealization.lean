import HotSpots.Core.Interval.IntervalMixedGround
import HotSpots.Core.Interval.IntervalNormalization
import HotSpots.Core.Interval.FormSimpleEigenspace

/-! The interval spectral interface, with an actual positive normalized mixed
ground state, compact eigenbases, form identities, min–max and heat operators. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff NNReal

namespace HotSpots.Interval

open WeightedSobolev

def normalizedMixedGround {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) :
    NormalizedMixedSolution A (mixedValue hA (continuousWeight hA w hw.continuousOn hp) 0) w := by
  let c := Classical.choice (exists_positive_mixed_ground hA w hw hp)
  exact normalizedOfPositive hA hw hp c.classical
    (mixed_ground_positive hA _) c.left_zero c.right_flux_zero c.positive

def mixedHeat {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (t : ℝ≥0) :
    ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.heatOperator (V := mixedSpace hA W) (H := ScalarL2 W)
    (mixedInclusion hA W) (mixedSpectrum hA W)
    (subspaceScalarMap_norm_le_one W (mixedSpace hA W)) t

def neumannHeat {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (t : ℝ≥0) :
    ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.heatOperator (scalarMap W) (neumannSpectrum hA W) (scalarMap_norm_le_one W) t

theorem mixed_minmax {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (n : ℕ) :
    mixedValue hA W n =
      sInf ((fun S : Submodule ℝ (mixedSpace hA W) =>
        sSup (Variational.rayleighValues (V := mixedSpace hA W) (H := ScalarL2 W) (mixedInclusion hA W) S)) ''
          {S | Module.finrank ℝ S = n + 1}) := by
  unfold mixedValue
  apply Variational.minmax (V := mixedSpace hA W) (H := ScalarL2 W)
  exact subspaceScalarMap_injective W (mixedSpace hA W) (domain_open A)

theorem mixed_energy_series {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (u : mixedSpace hA W) :
    HasSum (fun n => mixedValue hA W n *
      (inner ℝ (scalarMap W u.val) ((mixedSpectrum hA W).basis n)) ^ 2)
      (energy W u.val u.val) := by
  have h := Variational.energy_series (V := mixedSpace hA W) (H := ScalarL2 W)
    (mixedInclusion hA W) (mixedSpectrum hA W)
    (subspaceScalarMap_injective W (mixedSpace hA W) (domain_open A)) u
  change HasSum (fun n => mixedValue hA W n *
    (inner ℝ (scalarMap W u.val) ((mixedSpectrum hA W).basis n)) ^ 2)
    (Variational.energy (subspaceScalarMap W (mixedSpace hA W)) u u) at h
  rw [subspace_variational_energy W (mixedSpace hA W) u u] at h
  exact h

theorem mixed_form_domain_iff {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (f : ScalarL2 W) :
    f ∈ Set.range (mixedInclusion hA W) ↔
      Summable (fun n => (1 + mixedValue hA W n) *
        (inner ℝ f ((mixedSpectrum hA W).basis n)) ^ 2) := by
  unfold mixedValue
  apply Variational.form_domain_iff (V := mixedSpace hA W) (H := ScalarL2 W)
  exact subspaceScalarMap_injective W (mixedSpace hA W) (domain_open A)

theorem mixedHeat_continuous {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (f : ScalarL2 W) :
    Continuous (fun t : ℝ≥0 => mixedHeat hA W t f) := by
  unfold mixedHeat
  apply Variational.heatOperator_continuous

theorem mixedHeat_add {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (s t : ℝ≥0) :
    mixedHeat hA W (s + t) = (mixedHeat hA W s).comp (mixedHeat hA W t) := by
  unfold mixedHeat
  apply Variational.heatOperator_add

theorem neumann_zero {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) :
    Variational.formValue (scalarMap W) (neumannSpectrum hA W) 0 = 0 :=
  convexSpectrum_zero W (by decide) (domain_open A) (domain_bounded A)
    (domain_convex A) (domain_nonempty hA)

theorem neumann_first_positive {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) :
    0 < Variational.formValue (scalarMap W) (neumannSpectrum hA W) 1 :=
  convexSpectrum_first_positive W (by decide) (domain_open A) (domain_bounded A)
    (domain_convex A) (domain_nonempty hA)

end HotSpots.Interval
