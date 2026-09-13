import HotSpots.Foundations.CylinderMixedWeightChange
import HotSpots.Foundations.NeumannHeatScaling
import HotSpots.Foundations.FormHeat

/-! Constant rescaling preserves the cylinder mixed eigenproblem and heat.
This is the form-subspace counterpart of the full Neumann scaling result. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hconv : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B)) (c : ℝ≥0) (hc : 0 < c)

local notation "V" => W.scale c hc

theorem changeMixedWeight_scale_energy (u v : mixedSpace hA ho hb hconv hn W) :
    Variational.energy (mixedInclusion hA ho hb hconv hn V)
        (changeMixedWeight hA ho hb hconv hn W V u) (changeMixedWeight hA ho hb hconv hn W V v) =
      (c : ℝ) * Variational.energy (mixedInclusion hA ho hb hconv hn W) u v := by
  rw [mixed_variational_energy hA ho hb hconv hn V, changeMixedWeight_apply, changeMixedWeight_apply,
    WeightedSobolev.changeWeight_scale_energy W c hc,
    ← mixed_variational_energy hA ho hb hconv hn W]

theorem changeMixedWeight_scale_inner (u v : mixedSpace hA ho hb hconv hn W) :
    inner ℝ (mixedInclusion hA ho hb hconv hn V (changeMixedWeight hA ho hb hconv hn W V u))
        (mixedInclusion hA ho hb hconv hn V (changeMixedWeight hA ho hb hconv hn W V v)) =
      (c : ℝ) * inner ℝ (mixedInclusion hA ho hb hconv hn W u) (mixedInclusion hA ho hb hconv hn W v) := by
  change inner ℝ (scalarMap V (changeWeight W V u.val))
      (scalarMap V (changeWeight W V v.val)) = _
  rw [changeWeight_scalar W V u.val, changeWeight_scalar W V v.val]
  exact W.changeL2_scale_inner c hc (scalarMap W u.val) (scalarMap W v.val)

theorem changeMixedWeight_scale_eigen_iff {μ : ℝ} (u : mixedSpace hA ho hb hconv hn W) :
    Variational.IsEigenfunction (mixedInclusion hA ho hb hconv hn V) μ
        (changeMixedWeight hA ho hb hconv hn W V u) ↔
      Variational.IsEigenfunction (mixedInclusion hA ho hb hconv hn W) μ u := by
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
        (c : ℝ) * Variational.energy (mixedInclusion hA ho hb hconv hn W) u v =
            Variational.energy (mixedInclusion hA ho hb hconv hn V)
              (changeMixedWeight hA ho hb hconv hn W V u) (changeMixedWeight hA ho hb hconv hn W V v) :=
          (changeMixedWeight_scale_energy hA ho hb hconv hn W c hc u v).symm
        _ = μ * inner ℝ
              (mixedInclusion hA ho hb hconv hn V (changeMixedWeight hA ho hb hconv hn W V u))
              (mixedInclusion hA ho hb hconv hn V (changeMixedWeight hA ho hb hconv hn W V v)) :=
          hu.2 (changeMixedWeight hA ho hb hconv hn W V v)
        _ = μ * ((c : ℝ) * inner ℝ (mixedInclusion hA ho hb hconv hn W u)
              (mixedInclusion hA ho hb hconv hn W v)) := by
          exact congrArg (fun r : ℝ => μ * r) (changeMixedWeight_scale_inner hA ho hb hconv hn W c hc u v)
        _ = (c : ℝ) * (μ * inner ℝ (mixedInclusion hA ho hb hconv hn W u)
              (mixedInclusion hA ho hb hconv hn W v)) := by ring
  · intro hu
    refine ⟨?_, ?_⟩
    · change scalarMap V (changeWeight W V u.val) ≠ 0
      rw [changeWeight_scalar]
      have hu0 : scalarMap W u.val ≠ 0 := hu.1
      simpa only [map_zero] using (W.changeL2 V).injective.ne hu0
    · intro v
      let z : mixedSpace hA ho hb hconv hn W := changeMixedWeight hA ho hb hconv hn V W v
      have hz : changeMixedWeight hA ho hb hconv hn W V z = v := by
        apply Subtype.ext
        exact WeightedSobolev.changeWeight_inverse V W v.val
      rw [← hz]
      calc
        Variational.energy (mixedInclusion hA ho hb hconv hn V)
            (changeMixedWeight hA ho hb hconv hn W V u) (changeMixedWeight hA ho hb hconv hn W V z) =
          (c : ℝ) * Variational.energy (mixedInclusion hA ho hb hconv hn W) u z :=
            changeMixedWeight_scale_energy hA ho hb hconv hn W c hc u z
        _ = (c : ℝ) * (μ * inner ℝ (mixedInclusion hA ho hb hconv hn W u)
              (mixedInclusion hA ho hb hconv hn W z)) := by rw [hu.2 z]
        _ = μ * ((c : ℝ) * inner ℝ (mixedInclusion hA ho hb hconv hn W u)
              (mixedInclusion hA ho hb hconv hn W z)) := by ring
        _ = μ * inner ℝ
              (mixedInclusion hA ho hb hconv hn V (changeMixedWeight hA ho hb hconv hn W V u))
              (mixedInclusion hA ho hb hconv hn V (changeMixedWeight hA ho hb hconv hn W V z)) := by
            exact (congrArg (fun r : ℝ => μ * r) (changeMixedWeight_scale_inner hA ho hb hconv hn W c hc u z)).symm

end HotSpots.Cylinder
