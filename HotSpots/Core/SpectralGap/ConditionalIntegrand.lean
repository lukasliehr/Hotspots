import HotSpots.Core.SpectralGap.ConditionalAverage
import HotSpots.Core.SpectralGap.ConditionalHessianAE

/-! The actual conditional integrand and its parameter derivative on a
closed integration interval. The derivative retains every component of F. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

variable {n : ℕ}

def parameterDerivative (F : Space n → ℝ → ℝ) (y : Space n) (x : ℝ) : Space n →L[ℝ] ℝ :=
  fderiv ℝ (fun z => F z x) y

def conditionalIntegrand (A ε : ℝ) (a : Space n → ℝ) (F : Space n → ℝ → ℝ)
    (y : Space n) (x : ℝ) : ℝ := rho A ε (a y) x * F y x

def conditionalDerivative (A ε : ℝ) (a : Space n → ℝ) (F : Space n → ℝ → ℝ)
    (y : Space n) (x : ℝ) : Space n →L[ℝ] ℝ :=
  rho A ε (a y) x • parameterDerivative F y x -
    ((x - mean A ε (a y)) * rho A ε (a y) x * F y x) • fderiv ℝ a y

variable {A : ℝ} (hA : 0 < A) (ε : ℝ) {B : Set (Space n)}
  {a : Space n → ℝ} {F : Space n → ℝ → ℝ}

include hA in
theorem conditionalIntegrand_hasFDerivAt {y : Space n} {x : ℝ}
    (ha : DifferentiableAt ℝ a y) (hF : DifferentiableAt ℝ (fun z => F z x) y) :
    HasFDerivAt (fun z => conditionalIntegrand A ε a F z x)
      (conditionalDerivative A ε a F y x) y := by
  have hr := (rho_hasDerivAt hA ε (a y) x).comp_hasFDerivAt y ha.hasFDerivAt
  have h := hr.mul hF.hasFDerivAt
  convert! h using 1
  ext v
  simp [conditionalDerivative, parameterDerivative]
  ring

include hA in
theorem conditionalIntegrand_continuousOn (ha : ContinuousOn a B)
    (hF : ContinuousOn (Function.uncurry F) (B ×ˢ Icc 0 A)) :
    ContinuousOn (Function.uncurry (conditionalIntegrand A ε a F)) (B ×ˢ Icc 0 A) := by
  have hac : ContinuousOn (fun p : Space n × ℝ => a p.1) (B ×ˢ Icc 0 A) :=
    ha.comp continuous_fst.continuousOn (fun p hp => hp.1)
  exact ((rho_joint_continuous hA ε).comp_continuousOn
    (hac.prodMk continuous_snd.continuousOn)).mul hF

include hA in
theorem conditionalDerivative_continuousOn (ho : IsOpen B) (ha : ContDiffOn ℝ 1 a B)
    (hF : ContinuousOn (Function.uncurry F) (B ×ˢ Icc 0 A))
    (hF' : ContinuousOn (Function.uncurry (parameterDerivative F)) (B ×ˢ Icc 0 A)) :
    ContinuousOn (Function.uncurry (conditionalDerivative A ε a F)) (B ×ˢ Icc 0 A) := by
  have hac : ContinuousOn (fun p : Space n × ℝ => a p.1) (B ×ˢ Icc 0 A) :=
    ha.continuousOn.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have had : ContinuousOn (fun p : Space n × ℝ => fderiv ℝ a p.1) (B ×ˢ Icc 0 A) :=
    (ha.continuousOn_fderiv_of_isOpen ho le_rfl).comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hr := (rho_joint_continuous hA ε).comp_continuousOn (hac.prodMk continuous_snd.continuousOn)
  have hm := (mean_continuous hA ε).comp_continuousOn hac
  exact (hr.smul hF').sub ((((continuous_snd.continuousOn.sub hm).mul hr).mul hF).smul had)

end HotSpots.ConditionalKernel
