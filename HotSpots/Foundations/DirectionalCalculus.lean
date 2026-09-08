import HotSpots.Definitions

/-! Actual directional derivatives, product rules, and smooth mixed partial
commutation. These apply to spatial and space-time coordinate vectors. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def directional (v : E) (f : E → F) (x : E) : F := (fderiv ℝ f x) v

theorem directional_contDiffAt {f : E → F} {x : E} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x) (h : m + 1 ≤ n) (v : E) :
    ContDiffAt ℝ m (directional v f) x :=
  (hf.fderiv_right h).clm_apply contDiffAt_const

theorem directional_fderiv {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (directional v f) x = (fderiv ℝ (fderiv ℝ f) x).flip v := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y => (fderiv ℝ f y) v) x = _
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  ext u
  simp

theorem directional_second {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    directional v (directional w f) x = (fderiv ℝ (fderiv ℝ f) x) v w := by
  change (fderiv ℝ (directional w f) x) v = _
  rw [directional_fderiv hf]
  rfl

theorem directional_commute {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    directional v (directional w f) x = directional w (directional v f) x := by
  rw [directional_second hf, directional_second hf]
  exact hf.isSymmSndFDerivAt (by norm_num) v w

theorem directional_congr {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    directional v f x = directional v g x := by
  exact congrArg (fun L : E →L[ℝ] F => L v) h.fderiv_eq

theorem directional_third_swap {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    directional u (directional v (directional w f)) x =
      directional w (directional v (directional u f)) x := by
  rw [directional_commute (directional_contDiffAt hf (m := 2) (by norm_num) w) u v]
  have he : directional u (directional w f) =ᶠ[𝓝 x] directional w (directional u f) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact directional_commute (hy.of_le (by norm_num)) u w
  rw [directional_congr he v]
  exact directional_commute (directional_contDiffAt hf (m := 2) (by norm_num) u) v w

theorem directional_add {f g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    directional v (fun y => f y + g y) x = directional v f x + directional v g x := by
  simp only [directional, fderiv_fun_add hf hg, add_apply]

theorem directional_sub {f g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    directional v (fun y => f y - g y) x = directional v f x - directional v g x := by
  simp only [directional, fderiv_fun_sub hf hg, sub_apply]

theorem directional_const_smul {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (v : E) :
    directional v (fun y => c • f y) x = c • directional v f x := by
  change (fderiv ℝ (c • f) x) v = _
  rw [fderiv_const_smul hf]
  rfl

theorem directional_mul {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    directional v (fun y => f y * g y) x = f x * directional v g x + directional v f x * g x := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change (fderiv ℝ (f * g) x) v = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, directional]
  ring

theorem directional_square {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    directional v (fun y => f y ^ 2) x = 2 * f x * directional v f x := by
  have h := directional_mul hf hf v
  rw [show (fun y => f y ^ 2) = (fun y => f y * f y) by funext y; ring, h]
  ring

end HotSpots.ClassicalPDE
