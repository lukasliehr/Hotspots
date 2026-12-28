import HotSpots.Sobolev.Cylinder.CylinderAxialDerivative

/-! Linearity in the test direction reduces the cylinder weak identity to
its axial direction and the kernel of the axial coordinate. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots

def weakTestMap {d : ℕ} {K : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}
    (hf : MemLp f 2 (volume.restrict K)) (hG : MemLp G 2 (volume.restrict K))
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) : Space d →ₗ[ℝ] ℝ where
  toFun v := (∫ z in K, f z * fderiv ℝ φ z v) + ∫ z in K, inner ℝ (G z) v * φ z
  map_add' v w := by
    simp only [map_add, inner_add_right, mul_add, add_mul]
    rw [integral_add (f := fun z => f z * fderiv ℝ φ z v) (g := fun z => f z * fderiv ℝ φ z w)
      (hf.integrable_mul (test_fderiv_memLp hφ hcompact v))
      (hf.integrable_mul (test_fderiv_memLp hφ hcompact w)),
      integral_add (f := fun z => inner ℝ (G z) v * φ z) (g := fun z => inner ℝ (G z) w * φ z)
        ((hG.inner_const v).integrable_mul (test_memLp hφ hcompact))
        ((hG.inner_const w).integrable_mul (test_memLp hφ hcompact))]
    ring
  map_smul' c v := by
    simp only [map_smul, real_inner_smul_right, smul_eq_mul, RingHom.id_apply, mul_left_comm, mul_assoc, integral_const_mul]
    ring

namespace Cylinder

@[simp] theorem axial_axis (n : ℕ) : axial n (axis n) = 1 := by simp [axis]

theorem weak_test_of_axial_transverse {n : ℕ} {K : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : MemLp f 2 (volume.restrict K)) (hG : MemLp G 2 (volume.restrict K))
    {φ : Space (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hx : (∫ z in K, f z * fderiv ℝ φ z (axis n)) = -(∫ z in K, inner ℝ (G z) (axis n) * φ z))
    (ht : ∀ v : Space (n + 1), axial n v = 0 →
      (∫ z in K, f z * fderiv ℝ φ z v) = -(∫ z in K, inner ℝ (G z) v * φ z)) :
    ∀ v : Space (n + 1), (∫ z in K, f z * fderiv ℝ φ z v) = -(∫ z in K, inner ℝ (G z) v * φ z) := by
  let L := weakTestMap hf hG hφ hcompact
  have hx0 : L (axis n) = 0 := add_eq_zero_iff_eq_neg.mpr hx
  intro v
  have hv0 : axial n (v - axial n v • axis n) = 0 := by
    rw [map_sub, map_smul, axial_axis, smul_eq_mul, mul_one, sub_self]
  have hLv : L (v - axial n v • axis n) = 0 := add_eq_zero_iff_eq_neg.mpr (ht _ hv0)
  rw [map_sub, map_smul, hx0, smul_zero, sub_zero] at hLv
  exact add_eq_zero_iff_eq_neg.mp hLv

end Cylinder
end HotSpots
