import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! The line-segment energy estimate used in the convex cell Poincaré inequality. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.ConvexDomain

variable {d : ℕ}

theorem homothety_parameter_hasDerivAt (a x : Space d) (s : ℝ) :
    HasDerivAt (fun t => homothety a t x) (x - a) s := by
  convert ((hasDerivAt_id s).smul_const (x - a)).const_add a using 1 <;> first | rfl | simp

theorem segment_integral_gradient {f : Space d → ℝ} (hf : ContDiff ℝ 1 f)
    (x y : Space d) :
    (∫ s in Icc (0 : ℝ) 1, inner ℝ (gradient f (homothety y s x)) (x - y)) = f x - f y := by
  have hc : Continuous (fun s : ℝ => homothety y s x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hd (s : ℝ) : HasDerivAt (fun t => f (homothety y t x))
      (inner ℝ (gradient f (homothety y s x)) (x - y)) s := by
    simpa only [inner_gradient_left, Function.comp_def] using
      (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
        (homothety_parameter_hasDerivAt y x s)
  have hdercont : Continuous (fun s : ℝ => inner ℝ (gradient f (homothety y s x)) (x - y)) :=
    ((continuous_gradient hf).comp hc).inner continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s _ => hd s)
    (hdercont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hi
  simpa [homothety] using hi

theorem segment_energy_bound {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) (x y : Space d) :
    ‖f x - f y‖ ^ 2 ≤ ‖x - y‖ ^ 2 *
      ∫ s in Icc (0 : ℝ) 1, ‖gradient f (homothety y s x)‖ ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hc : Continuous (fun s : ℝ => homothety y s x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg : Continuous (fun s : ℝ => gradient f (homothety y s x)) :=
    (continuous_gradient hf).comp hc
  have hinner : MemLp (fun s : ℝ => inner ℝ (gradient f (homothety y s x)) (x - y)) 2 ν := by
    apply (memLp_two_iff_integrable_sq (hg.inner continuous_const).aestronglyMeasurable).mpr
    exact ((hg.inner continuous_const).pow 2).integrableOn_Icc
  have hj := L2Translation.norm_integral_sq_le hinner
  rw [segment_integral_gradient hf] at hj
  apply hj.trans
  rw [← integral_const_mul]
  apply integral_mono hinner.norm.integrable_sq ((hg.norm.pow 2).integrableOn_Icc.const_mul _)
  intro s
  have hi := norm_inner_le_norm (𝕜 := ℝ) (gradient f (homothety y s x)) (x - y)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hi
  dsimp only [Pi.pow_apply]
  nlinarith

theorem segment_energy_bound_of_dist_le {f : Space d → ℝ} (hf : ContDiff ℝ 1 f)
    (x y : Space d) {L : ℝ} (hL : 0 ≤ L) (hxy : dist x y ≤ L) :
    ‖f x - f y‖ ^ 2 ≤ L ^ 2 *
      ∫ s in Icc (0 : ℝ) 1, ‖gradient f (homothety y s x)‖ ^ 2 := by
  apply (segment_energy_bound hf x y).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hL).mpr (by simpa only [dist_eq_norm] using hxy)

end HotSpots.ConvexDomain
