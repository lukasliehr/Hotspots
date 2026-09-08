import HotSpots.Foundations.GaussianAffineIntegrationByParts

/-! The differentiable rotation and inverse moving frame on a product Gaussian space. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

def rotatedVelocity (d : ℕ) (t : ℝ) (z : Space d × Space d) : Space d :=
  -Real.sin t • z.1 + Real.cos t • z.2

theorem rotatedVelocity_continuous (d : ℕ) (t : ℝ) : Continuous (rotatedVelocity d t) := by
  unfold rotatedVelocity
  fun_prop

theorem rotatedFirst_hasDerivAt (d : ℕ) (z : Space d × Space d) (t : ℝ) :
    HasDerivAt (fun s => rotatedFirst d s z) (rotatedVelocity d t z) t :=
  ((Real.hasDerivAt_cos t).smul_const z.1).add ((Real.hasDerivAt_sin t).smul_const z.2)

theorem norm_rotatedVelocity_le (d : ℕ) (t : ℝ) (z : Space d × Space d) :
    ‖rotatedVelocity d t z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  apply (norm_affine_sample_le (-Real.sin t) (Real.cos t) z.1 z.2).trans
  simp only [abs_neg]
  exact add_le_add
    (by simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (norm_nonneg z.1))
    (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (norm_nonneg z.2))

theorem movingFrame_inverse (d : ℕ) (t : ℝ) (z : Space d × Space d) :
    Real.cos t • rotatedFirst d t z + (-Real.sin t) • rotatedVelocity d t z = z.1 := by
  calc
    _ = ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) • z.1 := by
      unfold rotatedFirst rotatedVelocity
      module
    _ = z.1 := by rw [Real.cos_sq_add_sin_sq, one_smul]

theorem rotation_integral (d : ℕ) (t : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space d × Space d → E}
    (hF : AEStronglyMeasurable F ((probability d).prod (probability d))) :
    (∫ z, F (ContinuousLinearMap.rotation t z) ∂(probability d).prod (probability d)) =
      ∫ z, F z ∂(probability d).prod (probability d) := by
  have hm : AEStronglyMeasurable F
      (((probability d).prod (probability d)).map (ContinuousLinearMap.rotation t)) := by
    rwa [rotation_map]
  have h := integral_map (ContinuousLinearMap.rotation (E := Space d) t).continuous.aemeasurable hm
  rw [rotation_map] at h
  exact h.symm

end HotSpots.StandardGaussian
