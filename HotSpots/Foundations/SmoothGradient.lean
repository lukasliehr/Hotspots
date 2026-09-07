import HotSpots.Foundations.WeakGradient

/-! Smooth functions and compact tests belong to the exact weak-gradient space.
Blueprint: `lem:smooth-weak-gradient`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology ContDiff

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)} {f : Space d → ℝ}

theorem continuous_gradient (hf : ContDiff ℝ 1 f) : Continuous (gradient f) := by
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
    (hf.continuous_fderiv (by simp))

theorem compactSupport_gradient (hc : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  apply hc.mono'
  intro x hx
  by_contra hn
  apply hx
  simp [gradient, fderiv_of_notMem_tsupport ℝ hn]

/-- The classical and distributional gradients agree whenever the C¹ pair is L². -/
theorem hasH1Gradient_of_contDiff (hf : ContDiff ℝ 1 f)
    (hf₂ : MemLp f 2 (volume.restrict K))
    (hG₂ : MemLp (gradient f) 2 (volume.restrict K)) :
    HasH1Gradient K f (gradient f) := by
  refine ⟨hf₂, hG₂, ?_⟩
  intro φ hφ hc hs v
  have hdf : Continuous (fun x => (fderiv ℝ f x) v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun x => (fderiv ℝ φ x) v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := φ) (v := v)
    ((hdf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul hdφ).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)
  have hleft : (∫ x in K, f x * (fderiv ℝ φ x) v) =
      ∫ x, f x * (fderiv ℝ φ x) v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    simp
  have hright : (∫ x in K, (fderiv ℝ f x) v * φ x) =
      ∫ x, (fderiv ℝ f x) v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  simp_rw [inner_gradient_left]
  rw [hleft, hright]
  exact hi

theorem hasH1Gradient_test (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasH1Gradient K f (gradient f) :=
  hasH1Gradient_of_contDiff (hf.of_le (by simp)) (test_memLp hf hc)
    ((continuous_gradient (hf.of_le (by simp))).memLp_of_hasCompactSupport
      (compactSupport_gradient hc))

theorem hasH1Gradient_const (K : Set (Space d))
    [IsFiniteMeasure (volume.restrict K)] (c : ℝ) :
    HasH1Gradient K (fun _ => c) (fun _ => 0) := by
  have h : gradient (fun _ : Space d => c) = fun _ => 0 := by
    funext x
    simp [gradient]
  rw [← h]
  apply hasH1Gradient_of_contDiff contDiff_const (memLp_const c)
  rw [h]
  exact MemLp.zero

end HotSpots
