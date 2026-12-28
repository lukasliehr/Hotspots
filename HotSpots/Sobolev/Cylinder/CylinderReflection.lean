import HotSpots.Ratio.WeakOrthogonalPullback
import HotSpots.Sobolev.Cylinder.CylinderSlab
import HotSpots.Sobolev.Cylinder.CylinderAxialDerivative

/-! The coordinate reflection is an actual Euclidean linear isometry.
It preserves the full symmetric slab and exchanges its two halves. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

def reflectionLinear (n : ℕ) : Space (n + 1) ≃ₗ[ℝ] Space (n + 1) where
  toFun z := point n (- (coordinate n z).1, (coordinate n z).2)
  invFun z := point n (- (coordinate n z).1, (coordinate n z).2)
  left_inv z := by simp only [coordinate_point, neg_neg, Prod.mk.eta, point_coordinate]
  right_inv z := by simp only [coordinate_point, neg_neg, Prod.mk.eta, point_coordinate]
  map_add' z w := by
    rw [map_add]
    simp only [Prod.fst_add, Prod.snd_add, neg_add]
    exact (point n).map_add (- (coordinate n z).1, (coordinate n z).2)
      (- (coordinate n w).1, (coordinate n w).2)
  map_smul' c z := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, neg_mul_eq_mul_neg]
    change point n (c • (- (coordinate n z).1, (coordinate n z).2)) = _
    exact (point n).map_smul c (- (coordinate n z).1, (coordinate n z).2)

theorem reflectionLinear_norm (n : ℕ) (z : Space (n + 1)) : ‖reflectionLinear n z‖ = ‖z‖ := by
  have he := norm_sq_split n (reflectionLinear n z)
  have hz := norm_sq_split n z
  change ‖reflectionLinear n z‖ ^ 2 =
    ‖(coordinate n (point n (- (coordinate n z).1, (coordinate n z).2))).1‖ ^ 2 +
    ‖(coordinate n (point n (- (coordinate n z).1, (coordinate n z).2))).2‖ ^ 2 at he
  simp only [coordinate_point, norm_neg] at he
  nlinarith [norm_nonneg (reflectionLinear n z), norm_nonneg z]

def reflection (n : ℕ) : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1) where
  toLinearEquiv := reflectionLinear n
  norm_map' := reflectionLinear_norm n

@[simp] theorem reflection_apply (n : ℕ) (z : Space (n + 1)) :
    reflection n z = point n (- (coordinate n z).1, (coordinate n z).2) := rfl

@[simp] theorem reflection_point (n : ℕ) (x : ℝ) (y : Space n) :
    reflection n (point n (x,y)) = point n (-x,y) := by
  simp only [reflection_apply, coordinate_point]

@[simp] theorem reflection_symm (n : ℕ) : (reflection n).symm = reflection n := by
  ext z
  rfl

@[simp] theorem reflection_involutive (n : ℕ) (z : Space (n + 1)) :
    reflection n (reflection n z) = z := by
  simpa only [reflection_symm] using (reflection n).symm_apply_apply z

@[simp] theorem axial_reflection (n : ℕ) (z : Space (n + 1)) :
    axial n (reflection n z) = - axial n z := by
  simp only [axial_apply, reflection_apply, point_head, coordinate_head]

@[simp] theorem transverse_reflection (n : ℕ) (z : Space (n + 1)) :
    (coordinate n (reflection n z)).2 = (coordinate n z).2 := by
  simp only [reflection_apply, coordinate_point]

theorem reflection_slab {n : ℕ} (a b : ℝ) (B : Set (Space n)) :
    reflection n ⁻¹' slab a b B = slab (-b) (-a) B := by
  ext z
  change ((a < (coordinate n (reflection n z)).1 ∧ (coordinate n (reflection n z)).1 < b) ∧
    (coordinate n (reflection n z)).2 ∈ B) ↔
    ((-b < (coordinate n z).1 ∧ (coordinate n z).1 < -a) ∧ (coordinate n z).2 ∈ B)
  simp only [reflection_apply, coordinate_point]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩,hy⟩

theorem reflection_symmetric_slab {n : ℕ} (A : ℝ) (B : Set (Space n)) :
    reflection n ⁻¹' slab (-A) A B = slab (-A) A B := by
  rw [reflection_slab, neg_neg]

theorem reflection_half {n : ℕ} (A : ℝ) (B : Set (Space n)) :
    reflection n ⁻¹' domain A B = slab (-A) 0 B := by
  change reflection n ⁻¹' slab 0 A B = _
  rw [reflection_slab, neg_zero]

theorem reflection_slab_preserving {n : ℕ} (a b : ℝ) (B : Set (Space n)) :
    MeasurePreserving (reflection n) (volume.restrict (slab (-b) (-a) B))
      (volume.restrict (slab a b B)) := by
  simpa only [reflection_slab] using Orthogonal.preserving (reflection n) (slab a b B)

theorem hasH1Gradient_reflection {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (slab a b B) f G) :
    HasH1Gradient (slab (-b) (-a) B) (fun z => f (reflection n z))
      (fun z => reflection n (G (reflection n z))) := by
  simpa only [reflection_slab, reflection_symm] using hf.orthogonal_pullback (reflection n)

end HotSpots.Cylinder
