import HotSpots.Barrel.OuterTrace.BarrelRadialGreenActual

/-! Exact ambient derivatives of a radial exponential, including the origin. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.Barrel

variable {p : ℕ}

def radialExponential (a b : ℝ) (x : Space p) : ℝ := Real.exp (a - b * ‖x‖ ^ 2)

theorem radialExponential_contDiff (a b : ℝ) :
    ContDiff ℝ ∞ (radialExponential (p := p) a b) :=
  (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).exp

theorem radialExponential_radial (a b : ℝ) :
    AmbientRadial (radialExponential (p := p) a b) := by
  intro x y h
  simp only [radialExponential, h]

theorem radialExponential_gradient (a b : ℝ) (x : Space p) :
    gradient (radialExponential a b) x =
      (-2 * b * radialExponential a b x) • x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hq : HasFDerivAt (fun y : Space p => a - b * ‖y‖ ^ 2)
      ((-2 * b) • innerSL ℝ x) x := by
    have hh := (hn.const_smul (-b)).const_add a
    have hlin : (-b) • (2 • innerSL ℝ x) = (-2 * b) • innerSL ℝ x := by
      ext v
      simp [two_smul, smul_eq_mul] <;> ring
    simpa only [Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg, hlin] using! hh
  have he : HasFDerivAt (radialExponential a b)
      (radialExponential a b x • ((-2 * b) • innerSL ℝ x)) x := by
    simpa only [radialExponential] using! hq.exp
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, he.fderiv, real_inner_smul_left]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, radialExponential]
  ring

theorem gradient_scalar_multiple {f : Space p → ℝ} (hf : Differentiable ℝ f)
    (c : ℝ) (x : Space p) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  have h := (hf x).hasFDerivAt.const_smul c
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
  exact congrArg (fun L : Space p →L[ℝ] ℝ => L v) h.fderiv

theorem coordinateDivergence_identity (x : Space p) :
    coordinateDivergence (fun y : Space p => y) x = (p : ℝ) := by
  have he (i : Fin p) :
      fderiv ℝ (fun y : Space p => y i) x (EuclideanSpace.single i 1) = 1 := by
    have hh : HasFDerivAt (fun y : Space p => y i)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).hasFDerivAt
    rw [hh.fderiv]
    simp
  simp only [coordinateDivergence, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem radialExponential_laplacian (a b : ℝ) (x : Space p) :
    (Δ (radialExponential (p := p) a b)) x =
      (-2 * b * p + 4 * b ^ 2 * ‖x‖ ^ 2) * radialExponential a b x := by
  have hsm : ContDiff ℝ 2 (radialExponential (p := p) a b) :=
    (radialExponential_contDiff a b).of_le (by decide)
  have hscalar : ContDiff ℝ 1 (fun y : Space p => -2 * b * radialExponential a b y) :=
    contDiff_const.mul ((radialExponential_contDiff a b).of_le (by simp))
  have hg : gradient (radialExponential (p := p) a b) =
      (fun y : Space p => (-2 * b * radialExponential a b y) • y) :=
    funext (radialExponential_gradient a b)
  rw [← coordinateDivergence_gradient hsm x, hg,
    coordinateDivergence_smul (V := fun y : Space p => y) hscalar contDiff_id,
    coordinateDivergence_identity, gradient_scalar_multiple
      ((radialExponential_contDiff a b).differentiable (by simp)),
    radialExponential_gradient, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

def exponentialBarrier (p : ℕ) (T c : ℝ) (x : Space p) : ℝ :=
  radialExponential (c * T) (c / (2 * p)) x

theorem exponentialBarrier_contDiff (p : ℕ) (T c : ℝ) :
    ContDiff ℝ ∞ (exponentialBarrier p T c) := radialExponential_contDiff _ _

theorem exponentialBarrier_eq {p : ℕ} (hp : 0 < p) (T c : ℝ) (x : Space p) :
    exponentialBarrier p T c x = Real.exp (c * (2 * T * p - ‖x‖ ^ 2) / (2 * p)) := by
  dsimp [exponentialBarrier, radialExponential]
  congr 1
  field_simp [(show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne')]

theorem exponentialBarrier_laplacian {p : ℕ} (hp : 0 < p) (T c : ℝ) (x : Space p) :
    (Δ (exponentialBarrier p T c)) x =
      (-c + c ^ 2 * ‖x‖ ^ 2 / (p : ℝ) ^ 2) * exponentialBarrier p T c x := by
  change (Δ (radialExponential (p := p) (c * T) (c / (2 * p)))) x =
    (-c + c ^ 2 * ‖x‖ ^ 2 / (p : ℝ) ^ 2) *
      radialExponential (c * T) (c / (2 * p)) x
  rw [radialExponential_laplacian]
  congr 1
  field_simp [(show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne')] <;> ring

end HotSpots.Barrel
