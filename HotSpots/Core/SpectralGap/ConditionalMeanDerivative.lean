import HotSpots.Core.SpectralGap.ConditionalIntegrand
import HotSpots.Core.SpectralGap.CompactFDerivIntegral

/-! Differentiating the actual conditional average yields the expectation
of the parameter derivative minus the covariance with the axial coordinate. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
  {a : Space n → ℝ} {F : Space n → ℝ → ℝ}

include hA in
theorem conditionalDerivative_integral (y : Space n)
    (hF : ContinuousOn (F y) (Icc 0 A))
    (hF' : ContinuousOn (parameterDerivative F y) (Icc 0 A)) :
    (∫ x in Ioo 0 A, conditionalDerivative A ε a F y x) =
      average A ε (a y) (parameterDerivative F y) -
        covariance A ε (a y) (F y) • fderiv ℝ a y := by
  have hfirst := (average_integrable hA ε (a y) hF').integrable
  have hc : ContinuousOn (fun x => (x - mean A ε (a y)) * rho A ε (a y) x * F y x) (Icc 0 A) := by
    exact (((continuous_id.sub continuous_const).continuousOn.mul
      (rho_continuous hA ε (a y)).continuousOn).mul hF)
  have hscalar : Integrable (fun x => (x - mean A ε (a y)) * rho A ε (a y) x * F y x)
      (volume.restrict (Ioo 0 A)) := (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable
  unfold conditionalDerivative
  rw [integral_sub (f := fun x => rho A ε (a y) x • parameterDerivative F y x)
    (g := fun x => ((x - mean A ε (a y)) * rho A ε (a y) x * F y x) • fderiv ℝ a y)
    hfirst (hscalar.smul_const _), integral_smul_const, ← covariance_eq_centered hA ε (a y) hF]
  rfl

include hA in
theorem conditional_average_hasFDerivAt {B : Set (Space n)} (ho : IsOpen B)
    (ha : ContDiffOn ℝ 1 a B)
    (hF : ContinuousOn (Function.uncurry F) (B ×ˢ Icc 0 A))
    (hF' : ContinuousOn (Function.uncurry (parameterDerivative F)) (B ×ˢ Icc 0 A))
    (hd : ∀ z ∈ B, ∀ x ∈ Icc 0 A, DifferentiableAt ℝ (fun w => F w x) z)
    {y : Space n} (hy : y ∈ B) :
    HasFDerivAt (fun z => average A ε (a z) (F z))
      (average A ε (a y) (parameterDerivative F y) -
        covariance A ε (a y) (F y) • fderiv ℝ a y) y := by
  obtain ⟨K, hK, hyK, hKB⟩ := exists_compact_subset ho hy
  have hi := conditionalIntegrand_continuousOn hA ε ha.continuousOn hF
  have hi' := conditionalDerivative_continuousOn hA ε ho ha hF hF'
  have h := compactParameterIntegral_hasFDerivAt
    (F := conditionalIntegrand A ε a F) (F' := conditionalDerivative A ε a F)
    A hK (mem_interior_iff_mem_nhds.mp hyK)
    (fun z hz => hi.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hKB hz, hx⟩))
    (hi'.mono (prod_mono hKB Subset.rfl))
    (fun z hz x hx => conditionalIntegrand_hasFDerivAt hA ε
      (((ha.differentiableOn (by norm_num)) z (hKB hz)).differentiableAt (ho.mem_nhds (hKB hz)))
      (hd z (hKB hz) x hx))
  have hFy : ContinuousOn (F y) (Icc 0 A) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hy, hx⟩)
  have hFy' : ContinuousOn (parameterDerivative F y) (Icc 0 A) :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hy, hx⟩)
  rw [conditionalDerivative_integral hA ε y hFy hFy'] at h
  exact h

end HotSpots.ConditionalKernel
