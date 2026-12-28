import HotSpots.Sobolev.Cylinder.CylinderCoordinates

/-! Exact splitting into the last real coordinate and the preceding Euclidean
coordinates, including both directions of volume preservation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.LastCoordinates

def measurable (n : ℕ) : Space (n + 1) ≃ᵐ ℝ × Space n :=
  ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

def linear (n : ℕ) : Space (n + 1) ≃ₗ[ℝ] ℝ × Space n where
  toEquiv := (measurable n).toEquiv
  map_add' := by
    intro x y
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      rfl
  map_smul' := by
    intro c x
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      rfl

def coordinate (n : ℕ) : Space (n + 1) ≃L[ℝ] ℝ × Space n :=
  (linear n).toContinuousLinearEquiv

abbrev point (n : ℕ) : (ℝ × Space n) ≃L[ℝ] Space (n + 1) := (coordinate n).symm

theorem coordinate_last (n : ℕ) (x : Space (n + 1)) : (coordinate n x).1 = x (Fin.last n) := rfl

theorem coordinate_init (n : ℕ) (x : Space (n + 1)) (i : Fin n) :
    (coordinate n x).2 i = x i.castSucc := by
  change x ((Fin.last n).succAbove i) = x i.castSucc
  rw [Fin.succAbove_last]

@[simp] theorem coordinate_point (n : ℕ) (z : ℝ × Space n) : coordinate n (point n z) = z :=
  (coordinate n).apply_symm_apply z

@[simp] theorem point_coordinate (n : ℕ) (z : Space (n + 1)) : point n (coordinate n z) = z :=
  (coordinate n).symm_apply_apply z

@[simp] theorem point_last (n : ℕ) (z : ℝ × Space n) : point n z (Fin.last n) = z.1 := by
  rw [← coordinate_last, coordinate_point]

@[simp] theorem point_init (n : ℕ) (z : ℝ × Space n) (i : Fin n) : point n z i.castSucc = z.2 i := by
  rw [← coordinate_init, coordinate_point]

theorem coordinate_preserving (n : ℕ) : MeasurePreserving (coordinate n) volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).comp
      (PiLp.volume_preserving_ofLp (Fin (n + 1))))

theorem point_preserving (n : ℕ) : MeasurePreserving (point n) volume volume := by
  have he := (coordinate n).toHomeomorph.toMeasurableEquiv.measurePreserving_symm volume
  change MeasurePreserving (point n) (Measure.map (coordinate n) volume) volume at he
  rwa [(coordinate_preserving n).map_eq] at he

end HotSpots.LastCoordinates
