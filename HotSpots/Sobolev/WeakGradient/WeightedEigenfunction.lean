import HotSpots.Sobolev.WeakGradient.WeightNormalization
import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-!
# Weighted weak eigenfunctions and normalization invariance

The derivative remains the original distributional gradient. Both sides of
the eigenfunction equation use the actual weighted measure and all H¹ tests.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal

namespace HotSpots.Weighted

variable {d : ℕ} {K : Set (Space d)}

def IsEigenfunction (w : BoundedWeight (volume.restrict K)) (μ : ℝ) (u : Space d → ℝ) : Prop :=
  (0 < ∫ x, (u x) ^ 2 ∂w.measure) ∧
  ∃ G : Space d → Space d, HasH1Gradient K u G ∧
    ∀ (v : Space d → ℝ) (Dv : Space d → Space d), HasH1Gradient K v Dv →
      (∫ x, inner ℝ (G x) (Dv x) ∂w.measure) =
        μ * (∫ x, u x * v x ∂w.measure)

theorem isEigenfunction_scale_iff (w : BoundedWeight (volume.restrict K))
    (c : ℝ≥0) (hc : 0 < c) {μ : ℝ} {u : Space d → ℝ} :
    IsEigenfunction (w.scale c hc) μ u ↔ IsEigenfunction w μ u := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  constructor
  · rintro ⟨hpos, G, hG, hweak⟩
    rw [w.integral_scale, smul_eq_mul] at hpos
    refine ⟨(mul_pos_iff_of_pos_left hcR).mp hpos, G, hG, ?_⟩
    intro v Dv hv
    have h := hweak v Dv hv
    rw [w.integral_scale, w.integral_scale, smul_eq_mul, smul_eq_mul] at h
    apply mul_left_cancel₀ hcR.ne'
    calc
      _ = μ * ((c : ℝ) * (∫ x, u x * v x ∂w.measure)) := h
      _ = _ := mul_left_comm _ _ _
  · rintro ⟨hpos, G, hG, hweak⟩
    refine ⟨?_, G, hG, ?_⟩
    · rw [w.integral_scale, smul_eq_mul]
      exact mul_pos hcR hpos
    · intro v Dv hv
      rw [w.integral_scale, w.integral_scale, smul_eq_mul, smul_eq_mul]
      calc
        _ = (c : ℝ) * (μ * (∫ x, u x * v x ∂w.measure)) :=
          congrArg (fun t : ℝ => (c : ℝ) * t) (hweak v Dv hv)
        _ = _ := mul_left_comm _ _ _

theorem isEigenfunction_normalize_iff (w : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (hK : volume.restrict K ≠ 0)
    {μ : ℝ} {u : Space d → ℝ} :
    IsEigenfunction (w.normalize hK) μ u ↔ IsEigenfunction w μ u :=
  isEigenfunction_scale_iff w _ _

end HotSpots.Weighted
