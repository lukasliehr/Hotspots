import HotSpots.Foundations.CompactSupportedSmoothIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Spatial differentiation of convolution against a compactly supported
finite measure, through the actual first and second Fréchet derivatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff
namespace HotSpots.CompactSupported

variable {d : ℕ} {μ : Measure (Space d)} [IsFiniteMeasure μ]
  {K : Set (Space d)} (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

include hK hμ

theorem convolution_contDiff {f : Space d → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (x - y) ∂μ) :=
  contDiff_integral hK hμ (hf.comp (contDiff_fst.sub contDiff_snd))

theorem convolution_hasFDerivAt {f : Space d → V} (hf : ContDiff ℝ ∞ f) (x : Space d) :
    HasFDerivAt (fun z => ∫ y, f (z - y) ∂μ) (∫ y, fderiv ℝ f (x - y) ∂μ) x := by
  have hF : ContDiff ℝ 1 (fun q : Space d × Space d => f (q.1 - q.2)) :=
    (hf.of_le (by simp)).comp (contDiff_fst.sub contDiff_snd)
  have he (y : Space d) : CompactParameter.baseDerivative (fun q : Space d × Space d =>
      f (q.1 - q.2)) (x, y) = fderiv ℝ f (x - y) := by
    have ha := CompactParameter.baseDerivative_hasFDerivAt (hF.differentiable one_ne_zero) x y
    have hb := ((hf.differentiable (by simp)) (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
    simpa only [ContinuousLinearMap.comp_id] using ha.unique hb
  simpa only [he] using hasFDerivAt_integral hK hμ hF x

theorem convolution_fderiv {f : Space d → V} (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (fun x => ∫ y, f (x - y) ∂μ) = fun x => ∫ y, fderiv ℝ f (x - y) ∂μ :=
  funext fun x => (convolution_hasFDerivAt hK hμ hf x).fderiv

theorem convolution_laplacian {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space d) :
    (Δ (fun z => ∫ y, f (z - y) ∂μ)) x = ∫ y, (Δ f) (x - y) ∂μ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hdd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hd.fderiv_right (by simp)
  have hi := integrable hK hμ (f := fun y : Space d => fderiv ℝ (fderiv ℝ f) (x - y))
    (hdd.continuous.comp (continuous_const.sub continuous_id))
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp_rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, convolution_fderiv hK hμ hf,
    convolution_fderiv hK hμ hd]
  have he (i : Fin d) :
      (∫ y, fderiv ℝ (fderiv ℝ f) (x - y) ∂μ) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) =
        ∫ y, (fderiv ℝ (fderiv ℝ f) (x - y)) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) ∂μ := by
    rw [ContinuousLinearMap.integral_apply hi]
    exact ContinuousLinearMap.integral_apply
      (integrable hK hμ ((hdd.continuous.comp (continuous_const.sub continuous_id)).clm_apply
        (continuous_const : Continuous (fun _ : Space d => EuclideanSpace.single i (1 : ℝ))))) _
  simp only [Matrix.cons_val_zero]
  simp_rw [he]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
      simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  · intro i _
    apply integrable hK hμ
    exact ((hdd.continuous.comp (continuous_const.sub continuous_id)).clm_apply
      (continuous_const : Continuous (fun _ : Space d => EuclideanSpace.single i (1 : ℝ)))).clm_apply
        (continuous_const : Continuous (fun _ : Space d => EuclideanSpace.single i (1 : ℝ)))

end HotSpots.CompactSupported
