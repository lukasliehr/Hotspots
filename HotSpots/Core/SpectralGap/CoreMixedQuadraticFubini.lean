import HotSpots.Core.SpectralGap.CoreMixedMoments

/-! Exact quadratic moment formulas for the actual mixed cylinder test. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.CoreMixed

open Cylinder WeightedSobolev

theorem square_fiber_integral {n : ℕ} (A ε : ℝ) (a : Space n → ℝ) (f : ℝ → ℝ) (y : Space n) :
    (∫ x in Ioo 0 A, ConditionalKernel.jointDensity ε a (point n (x, y)) •
      (axialLift n f (point n (x, y))) ^ 2) =
        ConditionalKernel.gaussianFactor y * moment A ε (a y) f := by
  simp only [ConditionalKernel.jointDensity_point, axialLift, axial_apply, point_head,
    smul_eq_mul, mul_assoc, integral_const_mul, moment]

variable {n : ℕ} {A ε : ℝ} {B : Set (Space n)} (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (W : Weight (domain A B)) {a : Space n → ℝ}
  (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
    ConditionalKernel.jointDensity ε a)

include ho hb hw in
theorem square_fiber_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 A)) :
    IntegrableOn (fun y => ConditionalKernel.gaussianFactor y * moment A ε (a y) f) B := by
  have hs := (W.memLp_iff.mpr (axialLift_memLp ho hb hf)).integrable_sq
  exact (weighted_fiber_integrable W hw hs).integral_prod_right.congr
    (Eventually.of_forall fun y => square_fiber_integral A ε a f y)

include ho hb hw in
theorem square_fubini {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 A)) :
    (∫ z, (axialLift n f z) ^ 2 ∂W.measure) =
      ∫ y in B, ConditionalKernel.gaussianFactor y * moment A ε (a y) f := by
  rw [weighted_fubini W hw ((W.memLp_iff.mpr (axialLift_memLp ho hb hf)).integrable_sq)]
  exact integral_congr_ae (Eventually.of_forall fun y => square_fiber_integral A ε a f y)

variable (hA : 0 < A) (hc : Convex ℝ B) (hn : B.Nonempty)

include hw in
theorem test_scalar_norm_moment : ‖scalarMap W (test hA ho hb hc hn W ε).val‖ ^ 2 =
    ∫ y in B, ConditionalKernel.gaussianFactor y * moment A ε (a y) (profile hA ε) := by
  rw [BoundedWeight.l2_norm_sq_integral]
  calc
    _ = ∫ z, (axialLift n (profile hA ε) z) ^ 2 ∂W.measure := by
      apply integral_congr_ae
      filter_upwards [test_scalar hA ho hb hc hn W ε] with z hz
      simp only [hz, Real.norm_eq_abs, sq_abs]
    _ = _ := square_fubini ho hb W hw (profile_smooth hA ε).continuousOn

include hw in
theorem test_energy_moment : energy W (test hA ho hb hc hn W ε).val (test hA ho hb hc hn W ε).val =
    ∫ y in B, ConditionalKernel.gaussianFactor y * moment A ε (a y) (slope hA ε) := by
  rw [energy_integral]
  calc
    _ = ∫ z, (axialLift n (slope hA ε) z) ^ 2 ∂W.measure := by
      apply integral_congr_ae
      filter_upwards [test_gradient hA ho hb hc hn W ε] with z hz
      simp only [hz, real_inner_self_eq_norm_sq, axialGradient_norm, sq_abs, axialLift]
    _ = _ := square_fubini ho hb W hw (slope_smooth hA ε).continuousOn

end HotSpots.CoreMixed
