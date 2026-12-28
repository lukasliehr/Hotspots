import HotSpots.Core.SpectralGap.CylinderTransverseDerivative
import HotSpots.Sobolev.WeakGradient.WeightedSobolev
import HotSpots.Core.SpectralGap.VarianceSmoothDensity

/-! Combine axial and transverse variance bounds in the actual weighted form norm. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.ProbabilityVariance

theorem norm_center_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (f : Lp ℝ 2 μ) : ‖FiniteMean.center μ f‖ ^ 2 = variance μ f := by
  have he : (Lp.memLp f).toLp f = f := Lp.ext (Lp.memLp f).coeFn_toLp
  exact (congrArg (fun g : Lp ℝ 2 μ => ‖FiniteMean.center μ g‖ ^ 2) he).symm.trans
    (norm_center_eq_variance (Lp.memLp f))

end HotSpots.ProbabilityVariance

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {K : Set (Space (n + 1))} (W : Weight K)

theorem gradient_energy_split (u : graph W) :
    (∫ z, (axial n (gradientMap W u z)) ^ 2 ∂W.measure) +
      (∫ z, ‖transverse n (gradientMap W u z)‖ ^ 2 ∂W.measure) = energy W u u := by
  have hx := ((axial n).comp_memLp' (Lp.memLp (gradientMap W u))).integrable_sq
  have hy := ((transverse n).comp_memLp' (Lp.memLp (gradientMap W u))).norm.integrable_sq
  simp only [Function.comp_apply] at hx hy
  rw [← integral_add hx hy, energy_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [real_inner_self_eq_norm_sq, norm_sq_split n]
    change ((coordinate n (gradientMap W u z)).1) ^ 2 + ‖(coordinate n (gradientMap W u z)).2‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]

theorem anisotropic_form_gap [IsProbabilityMeasure W.measure] {Cx Cy : ℝ}
    (hmax : 0 < max Cx Cy) (u : graph W)
    (hv : ProbabilityVariance.variance W.measure (scalarMap W u) ≤
      Cx * (∫ z, (axial n (gradientMap W u z)) ^ 2 ∂W.measure) +
        Cy * (∫ z, ‖transverse n (gradientMap W u z)‖ ^ 2 ∂W.measure)) :
    (max Cx Cy)⁻¹ * ‖FiniteMean.center W.measure (scalarMap W u)‖ ^ 2 ≤ energy W u u := by
  have hx : 0 ≤ ∫ z, (axial n (gradientMap W u z)) ^ 2 ∂W.measure := integral_nonneg fun _ => sq_nonneg _
  have hy : 0 ≤ ∫ z, ‖transverse n (gradientMap W u z)‖ ^ 2 ∂W.measure := integral_nonneg fun _ => sq_nonneg _
  have hsum := add_le_add (mul_le_mul_of_nonneg_right (le_max_left Cx Cy) hx)
    (mul_le_mul_of_nonneg_right (le_max_right Cx Cy) hy)
  have he : ProbabilityVariance.variance W.measure (scalarMap W u) ≤ max Cx Cy * energy W u u := by
    calc
      _ ≤ _ := hv.trans hsum
      _ = _ := by rw [← mul_add, gradient_energy_split]
  rw [ProbabilityVariance.norm_center_l2]
  calc
    _ ≤ (max Cx Cy)⁻¹ * (max Cx Cy * energy W u u) := mul_le_mul_of_nonneg_left he (inv_pos.mpr hmax).le
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hmax.ne', one_mul]

end HotSpots.Cylinder
