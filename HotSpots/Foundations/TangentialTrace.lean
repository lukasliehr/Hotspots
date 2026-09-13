import HotSpots.Foundations.TangentProjection

/-! Coordinate trace identities for the projection onto a sphere's tangent space. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

def coordinateTrace (M : Space n →L[ℝ] Space n) : ℝ :=
  ∑ i : Fin n, M (EuclideanSpace.single i 1) i

@[simp] theorem coordinateTrace_add (M N : Space n →L[ℝ] Space n) :
    coordinateTrace (M + N) = coordinateTrace M + coordinateTrace N := by
  simp [coordinateTrace, Finset.sum_add_distrib]

@[simp] theorem coordinateTrace_sub (M N : Space n →L[ℝ] Space n) :
    coordinateTrace (M - N) = coordinateTrace M - coordinateTrace N := by
  simp [coordinateTrace, Finset.sum_sub_distrib]

@[simp] theorem coordinateTrace_smul (a : ℝ) (M : Space n →L[ℝ] Space n) :
    coordinateTrace (a • M) = a * coordinateTrace M := by
  simp [coordinateTrace, Finset.mul_sum]

@[simp] theorem coordinateTrace_id :
    coordinateTrace (ContinuousLinearMap.id ℝ (Space n)) = n := by
  simp [coordinateTrace]

theorem sum_coordinates (v : Space n) :
    (∑ i : Fin n, v i • EuclideanSpace.single i 1) = v := by
  ext i
  simp [Pi.single_apply]

@[simp] theorem coordinateTrace_rank (L : Space n →L[ℝ] ℝ) (v : Space n) :
    coordinateTrace (L.smulRight v) = L v := by
  unfold coordinateTrace
  calc
    _ = ∑ i : Fin n, v i * L (EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      change L (EuclideanSpace.single i 1) * v i = _
      ring
    _ = L (∑ i : Fin n, v i • EuclideanSpace.single i 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = L v := by rw [sum_coordinates]

@[simp] theorem tangentProjection_self (u : Polar.UnitSphere n) : tangentProjection u u = 0 := by
  rw [tangentProjection_apply, sphere_inner_self, one_smul, sub_self]

theorem coordinateTrace_tangent (u : Polar.UnitSphere n) : coordinateTrace (tangentProjection u) = n - 1 := by
  rw [tangentProjection, coordinateTrace_sub, coordinateTrace_id, coordinateTrace_rank,
    innerSL_apply_apply, sphere_inner_self]

theorem coordinateTrace_left_tangent (u : Polar.UnitSphere n) (M : Space n →L[ℝ] Space n) :
    coordinateTrace ((tangentProjection u).comp M) = coordinateTrace M - inner ℝ (u : Space n) (M u) := by
  have he : (tangentProjection u).comp M = M - ((innerSL ℝ (u : Space n)).comp M).smulRight (u : Space n) := by
    ext v
    simp [tangentProjection_apply]
  rw [he, coordinateTrace_sub, coordinateTrace_rank]
  rfl

theorem coordinateTrace_right_tangent (u : Polar.UnitSphere n) (M : Space n →L[ℝ] Space n) :
    coordinateTrace (M.comp (tangentProjection u)) = coordinateTrace M - inner ℝ (u : Space n) (M u) := by
  have he : M.comp (tangentProjection u) = M - (innerSL ℝ (u : Space n)).smulRight (M u) := by
    ext v
    simp [tangentProjection_apply]
  rw [he, coordinateTrace_sub, coordinateTrace_rank]
  rfl

theorem coordinateTrace_double_tangent (u : Polar.UnitSphere n) (M : Space n →L[ℝ] Space n) :
    coordinateTrace ((tangentProjection u).comp (M.comp (tangentProjection u))) =
      coordinateTrace M - inner ℝ (u : Space n) (M u) := by
  rw [coordinateTrace_left_tangent, coordinateTrace_right_tangent]
  simp only [ContinuousLinearMap.comp_apply, tangentProjection_self, map_zero, inner_zero_right, sub_zero]

end HotSpots.RadialProjection
