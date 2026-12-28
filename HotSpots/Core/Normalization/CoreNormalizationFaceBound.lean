import HotSpots.Core.Normalization.CoreNormalizationDeficit
import HotSpots.Core.Normalization.GaussianCylinderEndpoint

/-! The actual end-face deficit is bounded by the positive profile mean and the Gaussian ball tail. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold GaussianPairing

private theorem point_axial_dist {n : ℕ} (s t : ℝ) (y : Space n) :
    dist (point n (s, y)) (point n (t, y)) = dist s t := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_sq_split n (point n (s, y) - point n (t, y))
  simp only [map_sub, coordinate_point, Prod.fst_sub, Prod.snd_sub, sub_self,
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at h
  rw [Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs]
  nlinarith [norm_nonneg (point n (s, y) - point n (t, y)), abs_nonneg (s - t)]

theorem gaussian_face_mean_bounds {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {v : ℝ≥0} (hv : 0 < v) :
    (∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y * u.value (point n (4, y))) ∈ Icc (0 : ℝ) 1 := by
  have huc : ContinuousOn (fun y => u.value (point n (4, y))) (closure (GaussianBall.ouDomain n)) :=
    u.continuous.comp ((point n).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => point_mem_closure IntervalBaseline.length_pos (by norm_num) hy)
  have hiu : IntegrableOn (fun y => ProductGaussian.density n v y * u.value (point n (4, y))) (GaussianBall.ouDomain n) :=
    ((ProductGaussian.density_continuous n v).continuousOn.mul huc).integrableOn_compact
      (GaussianBall.ouDomain_bounded n).isCompact_closure |>.mono_set subset_closure
  have hid : IntegrableOn (ProductGaussian.density n v) (GaussianBall.ouDomain n) :=
    (ProductGaussian.density_continuous n v).continuousOn.integrableOn_compact
      (GaussianBall.ouDomain_bounded n).isCompact_closure |>.mono_set subset_closure
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (GaussianBall.ouDomain_open n).measurableSet] with y hy
    exact mul_nonneg (ProductGaussian.piDensity_nonneg n v (WithLp.ofLp y))
      (normalizedCore_bounds hD hψ hb β hn u _ (point_mem_closure IntervalBaseline.length_pos (by norm_num) (subset_closure hy))).1
  · calc
      _ ≤ ∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y := by
        apply integral_mono_ae hiu hid
        filter_upwards [ae_restrict_mem (GaussianBall.ouDomain_open n).measurableSet] with y hy
        exact mul_le_of_le_one_right (ProductGaussian.piDensity_nonneg n v (WithLp.ofLp y))
          (normalizedCore_bounds hD hψ hb β hn u _ (point_mem_closure IntervalBaseline.length_pos (by norm_num) (subset_closure hy))).2
      _ = (ProductGaussian.probability n v).real (GaussianBall.ouDomain n) :=
        (productGaussian_real_eq_setIntegral hv.ne' (GaussianBall.ouDomain_open n).measurableSet).symm
      _ ≤ 1 := measureReal_le_one

theorem gaussian_face_deficit_le {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {r s η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (hη4 : η ≤ 4) (hε : D / n ∈ Icc (0 : ℝ) 1)
    (hu : ∀ z ∈ closure (domain 4 (GaussianBall.ouDomain n)),
      u.value z ≤ CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + r)
    {L P : ℝ≥0} (hL : LipschitzOnWith L u.value (closure (domain 4 (GaussianBall.ouDomain n))))
    (hP : LipschitzOnWith P (CoreMixed.profile IntervalBaseline.length_pos (D / n)) (Icc 0 4))
    (hc : |coefficient hD hψ hb β hn u - 1| ≤ r) {v : ℝ≥0} (hv : 0 < v)
    (hs : inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
      (coefficient hD hψ hb β hn u • profileL2 D hn -
        scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val) ≤ s) :
    1 - (∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y * u.value (point n (4, y))) ≤
      (1 - (ProductGaussian.probability n v).real (GaussianBall.ouDomain n)) +
        (s + 2 * r) / ((Real.exp (-24) / 4) * η) + ((P : ℝ) + L) * η := by
  let F := fun z => CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + r - u.value z
  have hF : ContinuousOn F (closure (domain 4 (GaussianBall.ouDomain n))) :=
    ((axialLift_continuousOn_closure (CoreMixed.profile_smooth IntervalBaseline.length_pos (D / n)).continuousOn).add continuousOn_const).sub u.continuous
  have hF0 : ∀ z ∈ closure (domain 4 (GaussianBall.ouDomain n)), 0 ≤ F z := by
    intro z hz
    exact sub_nonneg.mpr (hu z hz)
  have haxis : ∀ y ∈ closure (GaussianBall.ouDomain n),
      LipschitzOnWith (P + L) (fun x => F (point n (x, y))) (Icc 0 4) := by
    intro y hy
    have huv : LipschitzOnWith L (fun x => u.value (point n (x, y))) (Icc 0 4) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx z hz
      simpa only [point_axial_dist] using hL.dist_le_mul _ (point_mem_closure IntervalBaseline.length_pos hx hy)
        _ (point_mem_closure IntervalBaseline.length_pos hz hy)
    have hpadd : LipschitzOnWith P (fun x => CoreMixed.profile IntervalBaseline.length_pos (D / n) x + r) (Icc 0 4) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx z hz
      have he : dist (CoreMixed.profile IntervalBaseline.length_pos (D / n) x + r)
          (CoreMixed.profile IntervalBaseline.length_pos (D / n) z + r) =
          dist (CoreMixed.profile IntervalBaseline.length_pos (D / n) x)
            (CoreMixed.profile IntervalBaseline.length_pos (D / n) z) := by
        simp only [Real.dist_eq]
        congr 1
        ring
      rw [he]
      exact hP.dist_le_mul x hx z hz
    convert hpadd.sub huv using 1 <;> first | rfl | (funext x; simp only [F, ProductCylinderWeight.cylinder_point_axial])
  have he := cylinderDensity_endpoint_le IntervalBaseline.length_pos hn hε hv
    (deficitL2 hD hψ hb β hn u r) F (deficitL2_ae hD hψ hb β hn u r) hF hF0 haxis hη hη4
  have hm := deficit_gaussian_mean hD hψ hb β hn u hr hc hv hs
  have hden : 0 < (Real.exp (-24) / 4) * η := by positivity
  have he' : (∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y * F (point n (4, y))) ≤
      (s + 2 * r) / ((Real.exp (-24) / 4) * η) + ((P : ℝ) + L) * η := by
    norm_num only [NNReal.coe_add, show (-2 : ℝ) * 4 - 1 * 4 ^ 2 = -24 by norm_num] at he
    exact he.trans (add_le_add (div_le_div_of_nonneg_right hm hden.le) le_rfl)
  have hend : ∀ y : Space n, F (point n (4, y)) = 1 + r - u.value (point n (4, y)) := by
    intro y
    dsimp only [F]
    rw [ProductCylinderWeight.cylinder_point_axial]
    rw [show CoreMixed.profile IntervalBaseline.length_pos (D / n) 4 = 1 from
      (IntervalPerturbation.ground IntervalBaseline.length_pos 2 (D / n)).normalized]
  have huc : ContinuousOn (fun y => u.value (point n (4, y))) (closure (GaussianBall.ouDomain n)) :=
    u.continuous.comp ((point n).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => point_mem_closure IntervalBaseline.length_pos (by norm_num) hy)
  have hiu : IntegrableOn (fun y => ProductGaussian.density n v y * u.value (point n (4, y))) (GaussianBall.ouDomain n) :=
    ((ProductGaussian.density_continuous n v).continuousOn.mul huc).integrableOn_compact
      (GaussianBall.ouDomain_bounded n).isCompact_closure |>.mono_set subset_closure
  have hid : IntegrableOn (ProductGaussian.density n v) (GaussianBall.ouDomain n) :=
    (ProductGaussian.density_continuous n v).continuousOn.integrableOn_compact
      (GaussianBall.ouDomain_bounded n).isCompact_closure |>.mono_set subset_closure
  simp_rw [hend, mul_sub] at he'
  rw [integral_sub (hid.mul_const _) hiu, integral_mul_const,
    ← productGaussian_real_eq_setIntegral hv.ne' (GaussianBall.ouDomain_open n).measurableSet] at he'
  have hmass : 0 ≤ (ProductGaussian.probability n v).real (GaussianBall.ouDomain n) := measureReal_nonneg
  nlinarith only [he', mul_nonneg hmass hr]

end HotSpots.CoreNormalization
