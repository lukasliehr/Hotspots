import HotSpots.Core.Interval.IntervalWeightChange
import HotSpots.Heat.Continuity.NeumannHeatScaling
import HotSpots.Heat.Semigroup.FormHeat

/-! Constant rescaling preserves the interval mixed eigenproblem and heat.
This is the form-subspace counterpart of the full Neumann scaling result. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.Interval

open WeightedSobolev

variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
  (c : ℝ≥0) (hc : 0 < c)

local notation "V" => W.scale c hc

theorem changeMixedWeight_scale_energy (u v : mixedSpace hA W) :
    Variational.energy (mixedInclusion hA V)
        (changeMixedWeight hA W V u) (changeMixedWeight hA W V v) =
      (c : ℝ) * Variational.energy (mixedInclusion hA W) u v := by
  rw [mixedInclusion_energy hA V, changeMixedWeight_apply, changeMixedWeight_apply,
    WeightedSobolev.changeWeight_scale_energy W c hc,
    ← mixedInclusion_energy hA W]

theorem changeMixedWeight_scale_inner (u v : mixedSpace hA W) :
    inner ℝ (mixedInclusion hA V (changeMixedWeight hA W V u))
        (mixedInclusion hA V (changeMixedWeight hA W V v)) =
      (c : ℝ) * inner ℝ (mixedInclusion hA W u) (mixedInclusion hA W v) := by
  change inner ℝ (scalarMap V (changeWeight W V u.val))
      (scalarMap V (changeWeight W V v.val)) = _
  rw [changeWeight_scalar, changeWeight_scalar, W.changeL2_scale_inner c hc]
  rfl

theorem changeMixedWeight_scale_eigen_iff {μ : ℝ} (u : mixedSpace hA W) :
    Variational.IsEigenfunction (mixedInclusion hA V) μ
        (changeMixedWeight hA W V u) ↔
      Variational.IsEigenfunction (mixedInclusion hA W) μ u := by
  constructor
  · intro hu
    refine ⟨?_, ?_⟩
    · intro hz
      apply hu.1
      change scalarMap V (changeWeight W V u.val) = 0
      change scalarMap W u.val = 0 at hz
      rw [changeWeight_scalar, hz, map_zero]
    · intro v
      apply mul_left_cancel₀ (show (c : ℝ) ≠ 0 by exact_mod_cast hc.ne')
      calc
        (c : ℝ) * Variational.energy (mixedInclusion hA W) u v =
            Variational.energy (mixedInclusion hA V)
              (changeMixedWeight hA W V u) (changeMixedWeight hA W V v) :=
          (changeMixedWeight_scale_energy hA W c hc u v).symm
        _ = μ * inner ℝ
              (mixedInclusion hA V (changeMixedWeight hA W V u))
              (mixedInclusion hA V (changeMixedWeight hA W V v)) :=
          hu.2 (changeMixedWeight hA W V v)
        _ = μ * ((c : ℝ) * inner ℝ (mixedInclusion hA W u)
              (mixedInclusion hA W v)) := by
          rw [changeMixedWeight_scale_inner hA W c hc]
        _ = (c : ℝ) * (μ * inner ℝ (mixedInclusion hA W u)
              (mixedInclusion hA W v)) := by ring
  · intro hu
    refine ⟨?_, ?_⟩
    · change scalarMap V (changeWeight W V u.val) ≠ 0
      rw [changeWeight_scalar]
      have hu0 : scalarMap W u.val ≠ 0 := hu.1
      simpa only [map_zero] using (W.changeL2 V).injective.ne hu0
    · intro v
      let z : mixedSpace hA W := changeMixedWeight hA V W v
      have hz : changeMixedWeight hA W V z = v := by
        apply Subtype.ext
        exact WeightedSobolev.changeWeight_inverse V W v.val
      rw [← hz]
      calc
        Variational.energy (mixedInclusion hA V)
            (changeMixedWeight hA W V u) (changeMixedWeight hA W V z) =
          (c : ℝ) * Variational.energy (mixedInclusion hA W) u z :=
            changeMixedWeight_scale_energy hA W c hc u z
        _ = (c : ℝ) * (μ * inner ℝ (mixedInclusion hA W u)
              (mixedInclusion hA W z)) := by rw [hu.2 z]
        _ = μ * ((c : ℝ) * inner ℝ (mixedInclusion hA W u)
              (mixedInclusion hA W z)) := by ring
        _ = μ * inner ℝ
              (mixedInclusion hA V (changeMixedWeight hA W V u))
              (mixedInclusion hA V (changeMixedWeight hA W V z)) := by
            rw [changeMixedWeight_scale_inner hA W c hc]

end HotSpots.Interval
