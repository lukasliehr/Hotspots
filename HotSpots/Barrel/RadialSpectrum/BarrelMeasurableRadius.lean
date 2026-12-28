import HotSpots.Barrel.Geometry.BarrelGeometry

/-! A measurable positive total radius, equal to the prescribed radius on
the open base. Its values outside the base have no role in the barrel. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical

namespace HotSpots.Barrel

def interiorRadius {k : ℕ} (D : Set (Space k)) (R : Space k → ℝ) : Space k → ℝ :=
  D.piecewise R (fun _ => 1)

theorem interiorRadius_eq {k : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    {x : Space k} (hx : x ∈ D) : interiorRadius D R x = R x := piecewise_eq_of_mem D R _ hx

theorem interiorRadius_measurable {k : ℕ} {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) : Measurable (interiorRadius D R) :=
  (hR.mono subset_closure).measurable_piecewise continuousOn_const ho.measurableSet

theorem interiorRadius_pos {k : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    (hR : ∀ x ∈ D, 0 < R x) (x : Space k) : 0 < interiorRadius D R x := by
  by_cases hx : x ∈ D
  · rw [interiorRadius_eq hx]
    exact hR x hx
  · simp [interiorRadius, hx]

end HotSpots.Barrel
