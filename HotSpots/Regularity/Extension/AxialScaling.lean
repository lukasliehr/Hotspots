import HotSpots.Sobolev.Cylinder.CylinderCoordinates

/-! Scaling one axial coordinate and leaving the transverse coordinates fixed,
with an explicit inverse and exact directional action. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.AxialScaling
variable {n : ℕ}

def linear (n : ℕ) (t : ℝ) : Space (n + 1) →L[ℝ] Space (n + 1) :=
  (Cylinder.point n).toContinuousLinearMap.comp
    (((t • ContinuousLinearMap.fst ℝ ℝ (Space n)).prod (ContinuousLinearMap.snd ℝ ℝ (Space n))).comp
      (Cylinder.coordinate n).toContinuousLinearMap)

theorem linear_apply (t : ℝ) (x : Space (n + 1)) :
    linear n t x = Cylinder.point n (t * (Cylinder.coordinate n x).1, (Cylinder.coordinate n x).2) := rfl

theorem coordinate_linear (t : ℝ) (x : Space (n + 1)) :
    Cylinder.coordinate n (linear n t x) = (t * (Cylinder.coordinate n x).1, (Cylinder.coordinate n x).2) := by
  rw [linear_apply, Cylinder.coordinate_point]

theorem linear_point (t : ℝ) (s : ℝ) (y : Space n) :
    linear n t (Cylinder.point n (s, y)) = Cylinder.point n (t * s, y) := by
  rw [linear_apply, Cylinder.coordinate_point]

theorem linear_comp (s t : ℝ) (x : Space (n + 1)) : linear n s (linear n t x) = linear n (s * t) x := by
  apply (Cylinder.coordinate n).injective
  simp only [coordinate_linear, mul_assoc]

theorem linear_one (x : Space (n + 1)) : linear n 1 x = x := by
  rw [linear_apply, one_mul, Prod.eta, Cylinder.point_coordinate]

def equiv (n : ℕ) (t : ℝ) (ht : t ≠ 0) : Space (n + 1) ≃L[ℝ] Space (n + 1) where
  toFun := linear n t
  invFun := linear n t⁻¹
  left_inv x := by rw [linear_comp, inv_mul_cancel₀ ht, linear_one]
  right_inv x := by rw [linear_comp, mul_inv_cancel₀ ht, linear_one]
  map_add' := map_add (linear n t)
  map_smul' := fun c x => by simpa using map_smul (linear n t) c x
  continuous_toFun := (linear n t).continuous
  continuous_invFun := (linear n t⁻¹).continuous

theorem linear_zero_axis (t : ℝ) (y : Space n) : linear n t (Cylinder.point n (0, y)) = Cylinder.point n (0, y) := by
  rw [linear_point, mul_zero]

theorem linear_single (t : ℝ) (i : Fin (n + 1)) :
    linear n t (EuclideanSpace.single i 1) = (if i = 0 then t else 1) • EuclideanSpace.single i 1 := by
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [linear_apply, Cylinder.point_head, Cylinder.coordinate_head]
    by_cases hi : i = 0
    · subst i
      simp
    · simp [hi, Ne.symm hi]
  · rw [linear_apply, Cylinder.point_tail, Cylinder.coordinate_tail]
    by_cases hi : i = 0 <;> simp [hi]

end HotSpots.AxialScaling
