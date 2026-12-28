import HotSpots.Wings.SpectralLimit.WeightedSubsetIntegrals
import HotSpots.Wings.Confinement.WingFixedMoments
import HotSpots.Wings.Confinement.WingMassVanishing
import HotSpots.Core.SpectralGap.L2Covariance

/-! Actual wing mean and cross-integral bounds, and unnormalized confinement along arbitrary filters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal Topology

namespace HotSpots

theorem tendsto_zero_of_square {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto (fun i => f i ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hf
  change Tendsto (fun i => Real.sqrt (f i ^ 2)) l (𝓝 (Real.sqrt 0)) at h
  simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using h

namespace Wing
open WeightedSobolev

theorem outerDomain_measurable (n : ℕ) (m : ℝ) : MeasurableSet (outerDomain n m) :=
  (domain_open n m).measurableSet.diff isClosed_closure.measurableSet

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

theorem outer_cross_square_bound (ell : ℝ) (F G : graph (weight hc hm hM hn hE ell)) :
    (∫ z in outerDomain n m, density E c m ell z *
      (scalarMap (weight hc hm hM hn hE ell) F z * scalarMap (weight hc hm hM hn hE ell) G z)) ^ 2 ≤
      scalarMass hc hm hM hn hE ell F (outerDomain n m) * scalarMass hc hm hM hn hE ell G (outerDomain n m) := by
  let W := weight hc hm hM hn hE ell
  have h := FiniteMean.integral_mul_sq_le
    ((Lp.memLp (scalarMap W F)).mono_measure (Measure.restrict_le_self (s := outerDomain n m)))
    ((Lp.memLp (scalarMap W G)).mono_measure (Measure.restrict_le_self (s := outerDomain n m)))
  rw [W.setIntegral_real_density (weight_density hc hm hM hn hE ell) (outerDomain_measurable n m) (fun _ hz => hz.1),
    W.setIntegral_real_density (weight_density hc hm hM hn hE ell) (outerDomain_measurable n m) (fun _ hz => hz.1),
    W.setIntegral_real_density (weight_density hc hm hM hn hE ell) (outerDomain_measurable n m) (fun _ hz => hz.1)] at h
  exact h

theorem outer_mean_square_bound (ell : ℝ) (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (F : graph (weight hc hm hM hn hE ell)) :
    (∫ z in outerDomain n m, density E c m ell z * scalarMap (weight hc hm hM hn hE ell) F z) ^ 2 ≤
      scalarMass hc hm hM hn hE ell F (outerDomain n m) * (normalization E c m ell - coreNormalization E) := by
  let W := weight hc hm hM hn hE ell
  have h := FiniteMean.integral_mul_sq_le
    ((Lp.memLp (scalarMap W F)).mono_measure (Measure.restrict_le_self (s := outerDomain n m)))
    (memLp_const (μ := W.measure.restrict (outerDomain n m)) (1 : ℝ))
  simp only [mul_one, one_pow] at h
  rw [W.setIntegral_real_density (weight_density hc hm hM hn hE ell) (outerDomain_measurable n m) (fun _ hz => hz.1),
    W.setIntegral_real_density (weight_density hc hm hM hn hE ell) (outerDomain_measurable n m) (fun _ hz => hz.1),
    W.setIntegral_real_density (weight_density hc hm hM hn hE ell) (outerDomain_measurable n m) (fun _ hz => hz.1)] at h
  simp only [mul_one] at h
  rw [outer_density_mass hc hm hM hn hE ell hP] at h
  exact h

theorem unnormalized_wing_mass_vanishing {ι : Type*} {l : Filter ι}
    (e : ι → ℝ) (heℓ : Tendsto e l atTop) (hEV : ConvexOn ℝ univ E)
    (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (F : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in l,
      (∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z ^ 2 ∂probability hc hm hM hn hE (e i)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e i)) (F i) z‖ ^ 2 ∂probability hc hm hM hn hE (e i)) ≤ B) :
    Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0) := by
  have hv := wing_mass_vanishing_along hc hm hM hn hE e heℓ hEV he hP F hbound
  have hZ := (normalization_tendsto hc hm hM hn hE he (fun z hz => hP z (subset_closure hz))).comp heℓ
  have h := hv.mul hZ
  simp only [zero_mul] at h
  apply h.congr
  intro i
  simp only [Function.comp_apply]
  rw [probability_setIntegral hc hm hM hn hE (e i) (outerDomain_measurable n m) (fun _ hz => hz.1),
    div_mul_cancel₀ _ (normalization_pos hc hm hM hn hE (e i)).ne']
  rfl

theorem outer_cross_tendsto_zero {ι : Type*} {l : Filter ι}
    (e : ι → ℝ) (F G : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hF : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0))
    (hG : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (G i) (outerDomain n m)) l (𝓝 0)) :
    Tendsto (fun i => ∫ z in outerDomain n m, density E c m (e i) z *
      (scalarMap (weight hc hm hM hn hE (e i)) (F i) z * scalarMap (weight hc hm hM hn hE (e i)) (G i) z))
      l (𝓝 0) := by
  apply HotSpots.tendsto_zero_of_square
  exact squeeze_zero (fun _ => sq_nonneg _) (fun i => outer_cross_square_bound hc hm hM hn hE (e i) (F i) (G i))
    (by simpa only [zero_mul] using hF.mul hG)

theorem outer_mean_tendsto_zero {ι : Type*} {l : Filter ι}
    (e : ι → ℝ) (heℓ : Tendsto e l atTop)
    (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (F : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hF : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0)) :
    Tendsto (fun i => ∫ z in outerDomain n m, density E c m (e i) z *
      scalarMap (weight hc hm hM hn hE (e i)) (F i) z) l (𝓝 0) := by
  have hZ := ((normalization_tendsto hc hm hM hn hE he hP).comp heℓ).sub_const (coreNormalization E)
  apply HotSpots.tendsto_zero_of_square
  exact squeeze_zero (fun _ => sq_nonneg _) (fun i => outer_mean_square_bound hc hm hM hn hE (e i) hP (F i))
    (by simpa only [zero_mul, Function.comp_apply] using hF.mul hZ)

end Wing
end HotSpots
