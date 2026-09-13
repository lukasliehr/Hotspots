import HotSpots.Foundations.ScalarGaussianSecondDerivative

/-! Classical spatial regularity of affine Gaussian averages. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff
namespace HotSpots.ScalarGaussian

theorem average_spatial_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {C D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (a b : ℝ) : deriv (fun z => average f (a * z) b) =
      fun z => a * average (deriv f) (a * z) b :=
  funext fun z => (average_spatial_hasDerivAt hf hD hb hd a b z).deriv

theorem average_spatial_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {C D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (a b : ℝ) : ContDiff ℝ 1 (fun z => average f (a * z) b) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun z => (average_spatial_hasDerivAt hf hD hb hd a b z).differentiableAt, ?_⟩
  rw [average_spatial_deriv hf hD hb hd]
  exact continuous_const.mul ((average_continuous (hf.continuous_deriv le_rfl) hd).comp
    ((continuous_const.mul continuous_id).prodMk continuous_const))

theorem average_spatial_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (he : ∀ x, |deriv (deriv f) x| ≤ E) (a b : ℝ) :
    ContDiff ℝ 2 (fun z => average f (a * z) b) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨(average_spatial_contDiff_one hf₁ hD hb hd a b).differentiable one_ne_zero, ?_, ?_⟩
  · norm_num
  · rw [average_spatial_deriv hf₁ hD hb hd]
    exact contDiff_const.mul (average_spatial_contDiff_one hfd hE hd he a b)

theorem average_spatial_second_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (he : ∀ x, |deriv (deriv f) x| ≤ E) (a b : ℝ) :
    deriv (deriv (fun z => average f (a * z) b)) =
      fun z => a ^ 2 * average (deriv (deriv f)) (a * z) b := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  rw [average_spatial_deriv hf₁ hD hb hd]
  funext x
  have hh := (average_spatial_hasDerivAt hfd hE hd he a b x).const_mul a
  exact hh.deriv.trans (by ring)

end HotSpots.ScalarGaussian
