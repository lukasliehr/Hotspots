import HotSpots.Core.Interval.IntervalRealPair
import HotSpots.Core.Interval.IntervalWeightChange
import HotSpots.Core.Interval.IntervalMixedLowerBound

/-! Real all-H1 mixed eigenfunctions give actual mixed form vectors,
including after constant rescaling of their density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem MixedEquation.congr {A μ : ℝ} {w f g F G : ℝ → ℝ} (h : MixedEquation A μ w f g)
    (hf : f =ᵐ[volume.restrict (Ioo 0 A)] F) (hg : g =ᵐ[volume.restrict (Ioo 0 A)] G) :
    MixedEquation A μ w F G := by
  intro v h' hv hz
  calc
    _ = ∫ t in Ioo 0 A, w t * g t * h' t := by
      apply integral_congr_ae
      filter_upwards [hg] with t ht
      rw [ht]
    _ = μ * ∫ t in Ioo 0 A, w t * f t * v t := h v h' hv hz
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hf] with t ht
      rw [ht]

theorem MixedEquation.scale_weight {A μ : ℝ} {w f g : ℝ → ℝ} (h : MixedEquation A μ w f g) (r : ℝ) :
    MixedEquation A μ (fun t => r * w t) f g := by
  intro v h' hv hz
  have he := h v h' hv hz
  simp only [mul_assoc, integral_const_mul] at he ⊢
  rw [he]
  ring

def mixedOfRealPair {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) {f g : ℝ → ℝ}
    (hf : HasWeakDerivative (Ioo 0 A) f g) (h0 : ZeroLeft A f) : mixedSpace hA W :=
  ⟨ofRealPair W hf, real_test_mem_mixed hA W hf h0⟩

theorem mixedOfRealPair_eigen {A μ : ℝ} (hA : 0 < A) (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    {f g : ℝ → ℝ} (hf : HasWeakDerivative (Ioo 0 A) f g) (h0 : ZeroLeft A f)
    (heq : MixedEquation A μ w f g) (hpos : 0 < ∫ t in Ioo 0 A, w t * (f t) ^ 2) :
    Variational.IsEigenfunction (mixedInclusion hA W) μ (mixedOfRealPair hA W hf h0) := by
  refine ⟨?_, ?_⟩
  · change scalarMap W (ofRealPair W hf) ≠ 0
    intro hz
    have hn := ofRealPair_scalar_norm W w hIntegral hf
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
    linarith
  · intro v
    have hr := heq.congr (ofRealPair_scalar W hf).symm (ofRealPair_gradient W hf).symm
    have hform := (mixedEquation_iff_form hA W w hIntegral (ofRealPair W hf)).mp hr v.val v.property
    exact (mixedInclusion_energy hA W (mixedOfRealPair hA W hf h0) v).trans hform

end HotSpots.Interval
