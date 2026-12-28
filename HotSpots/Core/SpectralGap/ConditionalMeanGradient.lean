import HotSpots.Core.SpectralGap.ConditionalMeanDerivative

/-! The Fréchet conditional-mean identity expressed as a Euclidean
gradient, with the actual vector-valued conditional integral. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
  {a : Space n → ℝ} {F : Space n → ℝ → ℝ}

theorem parameterGradient_continuousOn (y : Space n)
    (hF' : ContinuousOn (parameterDerivative F y) (Icc 0 A)) :
    ContinuousOn (fun x => gradient (fun z => F z x) y) (Icc 0 A) := by
  exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp_continuousOn hF'

include hA in
theorem average_gradient_pairing (y : Space n) (b : ℝ)
    (hF' : ContinuousOn (parameterDerivative F y) (Icc 0 A)) (v : Space n) :
    inner ℝ (average A ε b (fun x => gradient (fun z => F z x) y)) v =
      average A ε b (parameterDerivative F y) v := by
  have hi := (average_integrable hA ε b (parameterGradient_continuousOn y hF')).integrable
  have hi' := (average_integrable hA ε b hF').integrable
  calc
    _ = inner ℝ v (∫ x in Ioo 0 A, rho A ε b x • gradient (fun z => F z x) y) := real_inner_comm _ _
    _ = ∫ x in Ioo 0 A, inner ℝ v (rho A ε b x • gradient (fun z => F z x) y) := (integral_inner hi v).symm
    _ = ∫ x in Ioo 0 A, (rho A ε b x • parameterDerivative F y x) v := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [real_inner_smul_right, real_inner_comm _ v, inner_gradient_left]
      rfl
    _ = _ := (ContinuousLinearMap.integral_apply hi' v).symm

include hA in
theorem conditional_average_gradient {B : Set (Space n)} (ho : IsOpen B)
    (ha : ContDiffOn ℝ 1 a B)
    (hF : ContinuousOn (Function.uncurry F) (B ×ˢ Icc 0 A))
    (hF' : ContinuousOn (Function.uncurry (parameterDerivative F)) (B ×ˢ Icc 0 A))
    (hd : ∀ z ∈ B, ∀ x ∈ Icc 0 A, DifferentiableAt ℝ (fun w => F w x) z)
    {y : Space n} (hy : y ∈ B) :
    gradient (fun z => average A ε (a z) (F z)) y =
      average A ε (a y) (fun x => gradient (fun z => F z x) y) -
        covariance A ε (a y) (F y) • gradient a y := by
  have he := conditional_average_hasFDerivAt hA ε ho ha hF hF' hd hy
  have hFy' : ContinuousOn (parameterDerivative F y) (Icc 0 A) :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hy, hx⟩)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, he.fderiv, inner_sub_left, real_inner_smul_left,
    inner_gradient_left, average_gradient_pairing hA ε y (a y) hFy' v]
  rfl

end HotSpots.ConditionalKernel
