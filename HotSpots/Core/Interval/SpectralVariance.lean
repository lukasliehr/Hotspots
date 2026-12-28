import HotSpots.Spectrum.Forms.ConstantMode
import HotSpots.Spectrum.Forms.FormMinMaxBounds
import HotSpots.Core.SpectralGap.ProbabilityVariance
import HotSpots.Core.SpectralGap.NormalizedIntegrals

/-! The actual first Neumann spectral value bounds all mean-zero weak pairs.
Probability normalization and centering give the all-function variance bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteMean

theorem inner_oneL2 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) : inner ℝ f (oneL2 μ) = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneL2_ae μ] with x hx
  simp [hx, RCLike.inner_apply]

end HotSpots.FiniteMean

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
  (ho : IsOpen K) (hc : IsPreconnected K)
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))
  (hz : Variational.formValue (scalarMap W) s 0 = 0)

include ho hc hz

theorem first_energy_of_integral_zero (u : graph W)
    (hm : (∫ x, scalarMap W u x ∂W.measure) = 0) :
    Variational.formValue (scalarMap W) s 1 * ‖scalarMap W u‖ ^ 2 ≤ energy W u u := by
  have hzero : Variational.IsEigenfunction (scalarMap W) 0 (Variational.formVector (scalarMap W) s 0) := by
    simpa only [hz] using Variational.formVector_eigen (scalarMap W) s 0
  obtain ⟨c, he⟩ := zero_eigenfunction_smul_constant W ho hc hzero
  have he₀ : s.basis 0 = c • FiniteMean.oneL2 W.measure := by
    rw [← Variational.formVector_scalar (scalarMap W) s 0, he, map_smul, constantOne_scalar]
  have hbound := Variational.energy_ge_of_coefficients_zero (scalarMap W) s
    (scalarMap_injective W ho) 1 u (fun i hi => by
      have hi₀ : i = 0 := by omega
      rw [hi₀, he₀, real_inner_smul_right, FiniteMean.inner_oneL2, hm, mul_zero])
  rwa [variational_energy] at hbound

theorem first_raw_energy_of_integral_zero {F : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient K F G) (hm : (∫ x, F x ∂W.measure) = 0) :
    Variational.formValue (scalarMap W) s 1 * (∫ x, F x ^ 2 ∂W.measure) ≤
      ∫ x, ‖G x‖ ^ 2 ∂W.measure := by
  have hbound := first_energy_of_integral_zero W ho hc s hz (ofHasH1Gradient W hf)
    ((integral_congr_ae (scalar_ofHasH1Gradient W hf)).trans hm)
  have hs : ‖scalarMap W (ofHasH1Gradient W hf)‖ ^ 2 = ∫ x, F x ^ 2 ∂W.measure := by
    rw [BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [scalar_ofHasH1Gradient W hf] with x hx
    simp only [hx, Real.norm_eq_abs, sq_abs]
  rw [hs, energy, real_inner_self_eq_norm_sq, BoundedWeight.l2_norm_sq_integral] at hbound
  rwa [integral_congr_ae ((gradient_ofHasH1Gradient W hf).mono
    fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)] at hbound

theorem normalized_variance_of_first_lower_bound (hK : volume.restrict K ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hl : ρ ≤ Variational.formValue (scalarMap W) s 1) :
    ProbabilityVariance.HasVarianceBound (W.normalize hK) ρ⁻¹ := by
  intro F G hf
  let V := W.normalize hK
  let c := ∫ x, F x ∂V.measure
  have hfV := V.memLp_iff.mpr hf.1
  have hfc : HasH1Gradient K (fun x => F x - c) G := by
    have ht := hf.sub (hasH1Gradient_const K c)
    have he : (G - fun _ => 0) = G := by funext x; exact sub_zero _
    rw [he] at ht
    exact ht
  have hmass : 0 < W.measure.real univ :=
    ENNReal.toReal_pos (W.mass_ne_zero hK) W.mass_lt_top.ne
  have hzeroV : (∫ x, F x - c ∂V.measure) = 0 := ProbabilityVariance.integral_center hfV
  have hzero : (∫ x, F x - c ∂W.measure) = 0 := by
    rw [W.integral_normalize hK, smul_eq_mul] at hzeroV
    exact (mul_eq_zero.mp hzeroV).resolve_left (inv_ne_zero hmass.ne')
  have hb := first_raw_energy_of_integral_zero W ho hc s hz hfc hzero
  have hn : 0 ≤ ∫ x, (F x - c) ^ 2 ∂W.measure := integral_nonneg fun _ => sq_nonneg _
  have hbρ := (mul_le_mul_of_nonneg_right hl hn).trans hb
  have hb' : (∫ x, (F x - c) ^ 2 ∂W.measure) ≤ ρ⁻¹ * ∫ x, ‖G x‖ ^ 2 ∂W.measure := by
    have ht : (∫ x, (F x - c) ^ 2 ∂W.measure) ≤ (∫ x, ‖G x‖ ^ 2 ∂W.measure) / ρ :=
      (le_div_iff₀ hρ).mpr (by nlinarith only [hbρ])
    simpa only [div_eq_mul_inv, mul_comm] using ht
  rw [ProbabilityVariance.variance_eq_centered hfV]
  change (∫ x, (F x - c) ^ 2 ∂(W.normalize hK).measure) ≤
    ρ⁻¹ * ∫ x, ‖G x‖ ^ 2 ∂(W.normalize hK).measure
  rw [W.integral_normalize hK,
    W.integral_normalize hK, smul_eq_mul, smul_eq_mul]
  have ht := mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr hmass.le)
  nlinarith only [ht]

end HotSpots.WeightedSobolev
