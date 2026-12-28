import HotSpots.Sobolev.Cylinder.CylinderCoordinates

/-! The product cylinder is an actual bounded open convex domain in the
original Euclidean space, with the exact Fubini change of variables. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}

theorem domain_open (hB : IsOpen B) : IsOpen (domain A B) :=
  (isOpen_Ioo.prod hB).preimage (coordinate n).continuous

theorem domain_convex (hB : Convex ℝ B) : Convex ℝ (domain A B) :=
  (convex_Ioo (0 : ℝ) A |>.prod hB).linear_preimage (coordinate n).toLinearMap

theorem domain_nonempty (hA : 0 < A) (hB : B.Nonempty) : (domain A B).Nonempty := by
  obtain ⟨y, hy⟩ := hB
  refine ⟨point n (A / 2, y), ?_⟩
  change coordinate n (point n (A / 2, y)) ∈ Ioo 0 A ×ˢ B
  rw [coordinate_point]
  exact ⟨⟨by linarith, by linarith⟩, hy⟩

theorem domain_bounded (hB : Bornology.IsBounded B) : Bornology.IsBounded (domain A B) := by
  have he : domain A B = point n '' (Ioo 0 A ×ˢ B) := by
    ext x
    constructor
    · intro hx
      exact ⟨coordinate n x, hx, point_coordinate n x⟩
    · rintro ⟨z, hz, rfl⟩
      simpa only [domain, mem_preimage, coordinate_point] using hz
  rw [he]
  exact (point n).lipschitz.isBounded_image ((isBounded_Ioo (0 : ℝ) A).prod hB)

theorem integral_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ) (B : Set (Space n)) (f : Space (n + 1) → E) :
    (∫ z, f (point n z) ∂(volume.restrict (Ioo 0 A)).prod (volume.restrict B)) =
      ∫ z in domain A B, f z :=
  (point_restrict A B).integral_comp (point n).toHomeomorph.measurableEmbedding f

end HotSpots.Cylinder
