import HotSpots.Core.Normalization.GaussianCylinderMeanIntegrable
import HotSpots.Core.Normalization.GaussianCylinderMass
import HotSpots.Core.Normalization.IntervalProbabilityRegularity
import HotSpots.Sobolev.Cylinder.CylinderTraceBoundary

/-! A positive Gaussian cylinder mean controls the end face for axially Lipschitz data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Metric
open scoped NNReal
namespace HotSpots.GaussianPairing
open WeightedSobolev ProductCylinderWeight

theorem cylinderDensity_endpoint_le {n : ℕ} {A ε ε₀ η : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hε : ε ∈ Icc 0 ε₀) {v : ℝ≥0} (hv : 0 < v)
    (f : ScalarL2 (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)))
    (F : Space (n + 1) → ℝ)
    (hf : f =ᵐ[(CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure] F)
    (hF : ContinuousOn F (closure (Cylinder.domain A (GaussianBall.ouDomain n))))
    (hF0 : ∀ z ∈ closure (Cylinder.domain A (GaussianBall.ouDomain n)), 0 ≤ F z)
    {L : ℝ≥0} (hL : ∀ y ∈ closure (GaussianBall.ouDomain n),
      LipschitzOnWith L (fun x => F (Cylinder.point n (x, y))) (Icc 0 A))
    (hη : 0 < η) (hηA : η ≤ A) :
    (∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y * F (Cylinder.point n (A, y))) ≤
      inner ℝ (cylinderDensity hA ε hn v) f / ((Real.exp (-2 * A - ε₀ * A ^ 2) / A) * η) + (L : ℝ) * η := by
  let B := GaussianBall.ouDomain n
  let d := ProductGaussian.density n v
  let m := (Real.exp (-2 * A - ε₀ * A ^ 2) / A) * η
  let J := fun y => ∫ x, F (Cylinder.point n (RealLine.coordinate x, y)) ∂(intervalWeight hA 2 ε).measure
  have hJ := cylinderDensity_mean_integrable hA ε hn hv f F hf
  have hJi : IntegrableOn (fun y => d y * J y) B := hJ
  have hd : IntegrableOn d B := (ProductGaussian.density_continuous n v).continuousOn.integrableOn_compact
    (GaussianBall.ouDomain_bounded n).isCompact_closure |>.mono_set subset_closure
  have hFc : ContinuousOn (fun y => F (Cylinder.point n (A, y))) (closure B) :=
    hF.comp ((Cylinder.point n).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => Cylinder.point_mem_closure hA ⟨hA.le, le_rfl⟩ hy)
  have hfi : IntegrableOn (fun y => d y * F (Cylinder.point n (A, y))) B :=
    ((ProductGaussian.density_continuous n v).continuousOn.mul hFc).integrableOn_compact
      (GaussianBall.ouDomain_bounded n).isCompact_closure |>.mono_set subset_closure
  have hi : (∫ y in B, d y * F (Cylinder.point n (A, y))) ≤
      ∫ y in B, d y * J y / m + d y * ((L : ℝ) * η) := by
    apply integral_mono_ae hfi ((hJi.div_const m).add (hd.mul_const _))
    filter_upwards [ae_restrict_mem (GaussianBall.ouDomain_open n).measurableSet] with y hy
    have hfy := (hL y (subset_closure hy)).continuousOn
    have he := IntervalPerturbation.endpoint_le_probability_mean hA (by norm_num : (0 : ℝ) ≤ 2) hε
      (IntervalPerturbation.realProbability_integrable hA 2 ε hfy)
      (IntervalPerturbation.realProbability_nonneg hA 2 ε (fun x hx =>
        hF0 _ (Cylinder.point_mem_closure hA hx (subset_closure hy))))
      (hL y (subset_closure hy)) hη hηA
    have hh := mul_le_mul_of_nonneg_left he (ProductGaussian.piDensity_nonneg n v (WithLp.ofLp y))
    change d y * F (Cylinder.point n (A, y)) ≤ d y * J y / m + d y * ((L : ℝ) * η)
    calc
      _ ≤ d y * (J y / m + (L : ℝ) * η) := hh
      _ = _ := by ring
  rw [integral_add (hJi.div_const m) (hd.mul_const _), integral_div, integral_mul_const,
    ← cylinderDensity_inner hA ε hn hv f F hf] at hi
  have hm : (∫ y in B, d y) ≤ 1 := by
    rw [← productGaussian_real_eq_setIntegral hv.ne' (GaussianBall.ouDomain_open n).measurableSet]
    exact measureReal_le_one
  exact hi.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hm (mul_nonneg L.coe_nonneg hη.le)).trans_eq (one_mul _)))

end HotSpots.GaussianPairing
