import HotSpots.Sobolev.Approximation.L2Translation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The lineAverage along a short line is a contraction in ambient L2 and
converges strongly to the original class as the line length tends to zero. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Translation
variable {d : ℕ}

abbrev Scalar (d : ℕ) := Lp ℝ 2 (volume : Measure (Space d))

def lineAverage (G : Scalar d) (v : Space d) (h : ℝ) : Scalar d :=
  ∫ θ in (0 : ℝ)..1, translate G (-(θ * h) • v)

theorem line_continuous (G : Scalar d) (v : Space d) (h : ℝ) :
    Continuous (fun θ : ℝ => translate G (-(θ * h) • v)) :=
  (translate_continuous G).comp ((continuous_id.mul_const h).neg.smul continuous_const)

theorem lineAverage_norm_le (G : Scalar d) (v : Space d) (h : ℝ) : ‖lineAverage G v h‖ ≤ ‖G‖ := by
  simpa only [lineAverage, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (fun θ _ => (norm_translate G (-(θ * h) • v)).le)

theorem lineAverage_zero (G : Scalar d) (v : Space d) : lineAverage G v 0 = G := by
  simp [lineAverage, translate_zero]

theorem lineAverage_continuous (G : Scalar d) (v : Space d) : Continuous (lineAverage G v) := by
  have he : lineAverage G v = fun h : ℝ => ∫ θ in Icc (0 : ℝ) 1, translate G (-(θ * h) • v) := by
    funext h
    rw [lineAverage, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [he]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact (translate_continuous G).comp ((continuous_snd.mul continuous_fst).neg.smul continuous_const)

theorem lineAverage_tendsto_zero (G : Scalar d) (v : Space d) :
    Tendsto (lineAverage G v) (𝓝 0) (𝓝 G) := by
  simpa only [lineAverage_zero] using (lineAverage_continuous G v).tendsto 0

theorem inner_lineAverage (G F : Scalar d) (v : Space d) (h : ℝ) :
    inner ℝ F (lineAverage G v h) = ∫ θ in (0 : ℝ)..1, inner ℝ F (translate G (-(θ * h) • v)) :=
  ((innerSL ℝ F).intervalIntegral_comp_comm ((line_continuous G v h).intervalIntegrable 0 1)).symm

end HotSpots.L2Translation
