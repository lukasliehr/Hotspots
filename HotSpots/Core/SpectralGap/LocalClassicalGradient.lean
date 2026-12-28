import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-! An L2 classical gradient on an open domain is its original weak
gradient. Differentiability is required only inside the domain. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem hasH1Gradient_of_differentiableOn {d : ℕ} {K : Set (Space d)} (ho : IsOpen K)
    {f : Space d → ℝ} (hf : DifferentiableOn ℝ f K)
    (hf₂ : MemLp f 2 (volume.restrict K))
    (hG₂ : MemLp (gradient f) 2 (volume.restrict K)) :
    HasH1Gradient K f (gradient f) := by
  refine ⟨hf₂, hG₂, ?_⟩
  intro φ hφ hc hs v
  have hd₂ : MemLp (fun x => (fderiv ℝ f x) v) 2 (volume.restrict K) := by
    apply MemLp.ae_eq _ ((innerSL ℝ v).comp_memLp' hG₂)
    exact Eventually.of_forall fun x => by
      change inner ℝ v (gradient f x) = (fderiv ℝ f x) v
      rw [real_inner_comm, inner_gradient_left]
  have hf'g : Integrable (fun x => (fderiv ℝ f x) v * φ x) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero
      (show IntegrableOn (fun x => (fderiv ℝ f x) v * φ x) K volume from
        hd₂.integrable_mul (test_memLp hφ hc))
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  have hfg' : Integrable (fun x => f x * (fderiv ℝ φ x) v) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero
      (show IntegrableOn (fun x => f x * (fderiv ℝ φ x) v) K volume from
        hf₂.integrable_mul (test_fderiv_memLp hφ hc v))
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    simp
  have hfg : Integrable (fun x => f x * φ x) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero
      (show IntegrableOn (fun x => f x * φ x) K volume from hf₂.integrable_mul (test_memLp hφ hc))
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x hx => (hf x (hs hx)).differentiableAt (ho.mem_nhds (hs hx)))
    (fun x _ => hφ.differentiable (by simp) x)
  have hleft : (∫ x in K, f x * (fderiv ℝ φ x) v) = ∫ x, f x * (fderiv ℝ φ x) v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    simp
  have hright : (∫ x in K, (fderiv ℝ f x) v * φ x) = ∫ x, (fderiv ℝ f x) v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  simp_rw [inner_gradient_left]
  rw [hleft, hright]
  exact hi

end HotSpots
