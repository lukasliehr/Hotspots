import HotSpots.Core.Interval.IntervalSpectrum
import HotSpots.Core.Interval.IntervalRealPair

/-! The actual mixed ground bounds every classical mixed eigenvalue. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem continuous_weighted_square_pos {A : ℝ} (hA : 0 < A) {w f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hf : ContinuousOn f (Icc 0 A)) (hne : ∃ t ∈ Icc 0 A, f t ≠ 0) :
    0 < ∫ t in Ioo 0 A, w t * (f t) ^ 2 := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 A)] (fun t => w t * (f t) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (hp t (Ioo_subset_Icc_self ht)).le (sq_nonneg _)
  have hi : IntegrableOn (fun t => w t * (f t) ^ 2) (Ioo 0 A) :=
    ((hw.mul (hf.pow 2)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  have hfz : f =ᵐ[volume.restrict (Ioo 0 A)] (fun _ => 0) := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (hp t (Ioo_subset_Icc_self htI)).ne')
  have hzero := continuous_representative_unique hA hf continuousOn_const hfz
  obtain ⟨t, ht, hne⟩ := hne
  exact hne (hzero ht)

theorem mixed_weak_eigenvalue_ge_ground {A μ : ℝ} (hA : 0 < A)
    (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    {f g : ℝ → ℝ} (hf : HasWeakDerivative (Ioo 0 A) f g) (h0 : ZeroLeft A f)
    (heq : MixedEquation A μ w f g) (hpos : 0 < ∫ t in Ioo 0 A, w t * (f t) ^ 2) :
    mixedValue hA W 0 ≤ μ := by
  let v : mixedSpace hA W := ⟨ofRealPair W hf, real_test_mem_mixed hA W hf h0⟩
  have hbound := mixed_ground_lower_bound hA W v
  change mixedValue hA W 0 * ‖scalarMap W (ofRealPair W hf)‖ ^ 2 ≤
    energy W (ofRealPair W hf) (ofRealPair W hf) at hbound
  rw [ofRealPair_scalar_norm W w hIntegral hf, ofRealPair_energy W w hIntegral hf] at hbound
  have henergy := heq f g hf h0
  simp only [mul_assoc, ← sq] at henergy
  rw [henergy] at hbound
  exact (mul_le_mul_iff_left₀ hpos).mp hbound

theorem mixed_classical_eigenvalue_ge_ground {A μ : ℝ} (hA : 0 < A)
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    {f g : ℝ → ℝ} (c : ClassicalFlux A μ w f g)
    (hne : ∃ t ∈ Icc 0 A, c.value t ≠ 0) (h0 : c.value 0 = 0) (hEnd : c.flux A = 0) :
    mixedValue hA (continuousWeight hA w hw.continuousOn hp) 0 ≤ μ := by
  have hdEnd : derivWithin c.value (Icc 0 A) A = 0 := by
    rw [c.derivWithin_value hA ⟨hA.le, le_rfl⟩, hEnd, zero_div]
  have hweak := classical_mixed_implies_weak hA w c.value hw hp c.value_contDiff
    (fun _ ht => c.classical_equation hA hp ht) h0 hdEnd
  exact mixed_weak_eigenvalue_ge_ground hA _ w
    (continuousWeight_integral_ambient hA w hw.continuousOn hp)
    hweak.1 hweak.2.1 hweak.2.2
    (continuous_weighted_square_pos hA hw.continuousOn hp c.value_contDiff.continuousOn hne)

end HotSpots.Interval
