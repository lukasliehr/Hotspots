import HotSpots.Core.SpectralGap.ConditionalKernel

/-! C1 regularity and logarithmic gradients of the actual finite partition integral. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.ConditionalKernel

theorem moment_continuous (A ε : ℝ) (k : ℕ) : Continuous (moment A ε k) :=
  (show Differentiable ℝ (moment A ε k) from
    fun a => (moment_hasDerivAt A ε k a).differentiableAt).continuous

theorem partition_contDiff (A ε : ℝ) : ContDiff ℝ 1 (partition A ε) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun a => (partition_hasDerivAt A ε a).differentiableAt, ?_⟩
  have he : deriv (partition A ε) = fun a => -moment A ε 1 a :=
    funext fun a => (partition_hasDerivAt A ε a).deriv
  rw [he]
  exact (moment_continuous A ε 1).neg

theorem log_scaled_partition {n : ℕ} {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (ε : ℝ) (a : Space n → ℝ) :
    (fun y => Real.log (c * partition A ε (a y))) =
      fun y => Real.log c + Real.log (partition A ε (a y)) := by
  funext y
  exact Real.log_mul hc.ne' (partition_pos hA ε (a y)).ne'

theorem gradient_log_scaled_partition {n : ℕ} {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (ε : ℝ) (a : Space n → ℝ) (y : Space n) :
    gradient (fun z => Real.log (c * partition A ε (a z))) y =
      gradient (fun z => Real.log (partition A ε (a z))) y := by
  rw [log_scaled_partition hA hc]
  simp only [gradient, fderiv_const_add]

end HotSpots.ConditionalKernel
