import HotSpots.Sobolev.Interval.RealLine

/-! Split the original Euclidean coordinates into an axial real coordinate
and a transverse Euclidean vector. The original Euclidean norm is retained;
the product is used for Fubini, with the exact product volume. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Cylinder

def coordinateMeasurable (n : ℕ) : Space (n + 1) ≃ᵐ ℝ × Space n :=
  ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

def coordinateLinear (n : ℕ) : Space (n + 1) ≃ₗ[ℝ] ℝ × Space n where
  toEquiv := (coordinateMeasurable n).toEquiv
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
  (coordinateLinear n).toContinuousLinearEquiv

abbrev point (n : ℕ) : (ℝ × Space n) ≃L[ℝ] Space (n + 1) := (coordinate n).symm

@[simp] theorem coordinate_head (n : ℕ) (z : Space (n + 1)) : (coordinate n z).1 = z 0 := rfl

@[simp] theorem coordinate_tail (n : ℕ) (z : Space (n + 1)) (i : Fin n) :
    (coordinate n z).2 i = z i.succ := rfl

@[simp] theorem coordinate_point (n : ℕ) (z : ℝ × Space n) : coordinate n (point n z) = z :=
  (coordinate n).apply_symm_apply z

@[simp] theorem point_coordinate (n : ℕ) (z : Space (n + 1)) : point n (coordinate n z) = z :=
  (coordinate n).symm_apply_apply z

@[simp] theorem point_head (n : ℕ) (z : ℝ × Space n) : point n z 0 = z.1 :=
  congrArg Prod.fst (coordinate_point n z)

@[simp] theorem point_tail (n : ℕ) (z : ℝ × Space n) (i : Fin n) : point n z i.succ = z.2 i :=
  congrArg (fun q : ℝ × Space n => q.2 i) (coordinate_point n z)

theorem norm_sq_split (n : ℕ) (z : Space (n + 1)) :
    ‖z‖ ^ 2 = ‖(coordinate n z).1‖ ^ 2 + ‖(coordinate n z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_head_le (n : ℕ) (z : Space (n + 1)) : ‖(coordinate n z).1‖ ≤ ‖z‖ := by
  have h := norm_sq_split n z
  nlinarith [norm_nonneg ((coordinate n z).1), norm_nonneg z, sq_nonneg ‖(coordinate n z).2‖]

theorem coordinate_preserving (n : ℕ) : MeasurePreserving (coordinate n) volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (n + 1))))

theorem point_preserving (n : ℕ) : MeasurePreserving (point n) volume volume := by
  have h := (coordinate n).toHomeomorph.toMeasurableEquiv.measurePreserving_symm volume
  change MeasurePreserving (point n) (Measure.map (coordinate n) volume) volume at h
  rwa [(coordinate_preserving n).map_eq] at h

def domain {n : ℕ} (A : ℝ) (B : Set (Space n)) : Set (Space (n + 1)) :=
  coordinate n ⁻¹' (Ioo 0 A ×ˢ B)

theorem coordinate_restrict {n : ℕ} (A : ℝ) (B : Set (Space n)) :
    MeasurePreserving (coordinate n) (volume.restrict (domain A B))
      ((volume.restrict (Ioo 0 A)).prod (volume.restrict B)) := by
  refine ⟨(coordinate n).continuous.measurable, ?_⟩
  have h := (coordinate n).toHomeomorph.toMeasurableEquiv.restrict_map volume (Ioo 0 A ×ˢ B)
  change (Measure.map (coordinate n) volume).restrict (Ioo 0 A ×ˢ B) =
    Measure.map (coordinate n) (volume.restrict (domain A B)) at h
  rw [← h, (coordinate_preserving n).map_eq]
  exact (Measure.prod_restrict (μ := volume) (ν := volume) (Ioo 0 A) B).symm

theorem point_restrict {n : ℕ} (A : ℝ) (B : Set (Space n)) :
    MeasurePreserving (point n) ((volume.restrict (Ioo 0 A)).prod (volume.restrict B))
      (volume.restrict (domain A B)) := by
  have h := (coordinate n).toHomeomorph.toMeasurableEquiv.measurePreserving_symm
    (volume.restrict (domain A B))
  change MeasurePreserving (point n)
    (Measure.map (coordinate n) (volume.restrict (domain A B))) _ at h
  rwa [(coordinate_restrict A B).map_eq] at h

end HotSpots.Cylinder
