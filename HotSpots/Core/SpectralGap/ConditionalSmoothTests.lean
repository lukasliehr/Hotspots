import HotSpots.Core.SpectralGap.ConditionalMeanGradient
import HotSpots.Core.SpectralGap.ConditionalAverageMoments

/-! Discharging all partial-derivative continuity assumptions from an
actual C1 test on a neighborhood of the closed integration cylinder. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {F : Space n → ℝ → ℝ}

theorem parameterDerivative_eq_comp {y : Space n} {x : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (y, x)) :
    parameterDerivative F y x =
      (fderiv ℝ (Function.uncurry F) (y, x)).comp (ContinuousLinearMap.inl ℝ (Space n) ℝ) := by
  exact (hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y x)).fderiv

theorem parameterDerivative_continuousOn {U : Set (Space n × ℝ)} (ho : IsOpen U)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) U) :
    ContinuousOn (Function.uncurry (parameterDerivative F)) U := by
  apply ((hF.continuousOn_fderiv_of_isOpen ho le_rfl).clm_comp continuousOn_const).congr
  intro p hp
  exact parameterDerivative_eq_comp
    (((hF.differentiableOn (by norm_num)) p hp).differentiableAt (ho.mem_nhds hp))

theorem parameter_differentiableAt {U : Set (Space n × ℝ)} (ho : IsOpen U)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) U) {y : Space n} {x : ℝ} (hp : (y, x) ∈ U) :
    DifferentiableAt ℝ (fun z => F z x) y := by
  exact (((hF.differentiableOn (by norm_num)) (y, x) hp).differentiableAt
    (ho.mem_nhds hp)).comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y x).differentiableAt

theorem conditional_average_gradient_of_smooth {A : ℝ} (hA : 0 < A) (ε : ℝ)
    {B : Set (Space n)} {a : Space n → ℝ} (ho : IsOpen B) (ha : ContDiffOn ℝ 1 a B)
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (hFU : ContDiffOn ℝ 1 (Function.uncurry F) U)
    (hBU : B ×ˢ Icc 0 A ⊆ U) {y : Space n} (hy : y ∈ B) :
    gradient (fun z => average A ε (a z) (F z)) y =
      average A ε (a y) (fun x => gradient (fun z => F z x) y) -
        covariance A ε (a y) (F y) • gradient a y := by
  apply conditional_average_gradient hA ε ho ha (hFU.continuousOn.mono hBU)
    ((parameterDerivative_continuousOn hU hFU).mono hBU) _ hy
  exact fun z hz x hx => parameter_differentiableAt hU hFU (hBU ⟨hz, hx⟩)

end HotSpots.ConditionalKernel
