import HotSpots.Core.Potential.FiniteExceptionConvexity

/-! Exact derivatives of both signed branches of the core potential along affine lines. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff RealInnerProductSpace

namespace HotSpots.CorePotential

variable {n : ℕ}

def curve (q : ℝ → ℝ) (ε D x α : ℝ) (y v : Space n) (t : ℝ) : ℝ :=
  ε * (q t * (x + t * α)) + D / n * (x + t * α) ^ 2 + ‖CoreStatistics.line y v t‖ ^ 2

def curveFirst (q : ℝ → ℝ) (ε D x α : ℝ) (y v : Space n) (t : ℝ) : ℝ :=
  ε * (deriv q t * (x + t * α) + q t * α) +
    D / n * (2 * (x + t * α) * α) + 2 * inner ℝ (CoreStatistics.line y v t) v

def curveSecond (q : ℝ → ℝ) (ε D x α : ℝ) (v : Space n) (t : ℝ) : ℝ :=
  ε * (deriv (deriv q) t * (x + t * α) + 2 * deriv q t * α) +
    2 * D / n * α ^ 2 + 2 * ‖v‖ ^ 2

theorem curve_contDiff {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q)
    (ε D x α : ℝ) (y v : Space n) : ContDiff ℝ 1 (curve q ε D x α y v) := by
  unfold curve
  have hy : ContDiff ℝ 1 (fun t => ‖CoreStatistics.line y v t‖ ^ 2) :=
    ((CoreStatistics.line_contDiff y v).of_le (by decide)).norm_sq ℝ
  fun_prop

theorem curve_hasDerivAt {q : ℝ → ℝ} (hq : Differentiable ℝ q)
    (ε D x α : ℝ) (y v : Space n) (t : ℝ) :
    HasDerivAt (curve q ε D x α y v) (curveFirst q ε D x α y v t) t := by
  have hx : HasDerivAt (fun s : ℝ => x + s * α) α t := by
    simpa using ((hasDerivAt_id t).mul_const α).const_add x
  have h := ((((hq t).hasDerivAt.fun_mul hx).const_mul ε).fun_add
    ((hx.fun_pow 2).const_mul (D / n))).fun_add (CoreStatistics.line_hasDerivAt y v t).norm_sq
  unfold curve curveFirst
  convert h using 1 <;> first | rfl | norm_num

theorem curve_deriv {q : ℝ → ℝ} (hq : Differentiable ℝ q)
    (ε D x α : ℝ) (y v : Space n) :
    deriv (curve q ε D x α y v) = curveFirst q ε D x α y v := by
  funext t
  exact (curve_hasDerivAt hq ε D x α y v t).deriv

theorem curve_second_hasDerivAt {q : ℝ → ℝ} (hq : Differentiable ℝ q)
    (ε D x α : ℝ) (y v : Space n) {t : ℝ} (hq' : DifferentiableAt ℝ (deriv q) t) :
    HasDerivAt (deriv (curve q ε D x α y v)) (curveSecond q ε D x α v t) t := by
  rw [curve_deriv hq]
  have hx : HasDerivAt (fun s : ℝ => x + s * α) α t := by
    simpa using ((hasDerivAt_id t).mul_const α).const_add x
  have hi : HasDerivAt (fun s => 2 * inner ℝ (CoreStatistics.line y v s) v) (2 * ‖v‖ ^ 2) t := by
    simpa using (((CoreStatistics.line_hasDerivAt y v t).inner ℝ (hasDerivAt_const t v)).const_mul 2)
  have h := (((hq'.hasDerivAt.fun_mul hx).fun_add ((hq t).hasDerivAt.mul_const α)).const_mul ε).fun_add
    (((hx.const_mul 2).mul_const α).const_mul (D / n))
  unfold curveFirst curveSecond
  convert h.fun_add hi using 1 <;> first | rfl | ring

end HotSpots.CorePotential
