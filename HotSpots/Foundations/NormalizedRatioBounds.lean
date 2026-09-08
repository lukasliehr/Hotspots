import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Sharp comparison bounds survive probability normalization. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace HotSpots.DensityComparison

theorem normalized_ratio_algebra {f g F G c : ℝ}
    (hg : 0 < g) (hF : 0 < F) (hG : 0 < G) (hc : 0 < c)
    (hlo : c ≤ f / g) (hhi : f / g ≤ 1)
    (hFlo : c * G ≤ F) (hFhi : F ≤ G) :
    c ≤ (f / F) / (g / G) ∧ (f / F) / (g / G) ≤ c⁻¹ := by
  have hq : 0 ≤ f / g := hc.le.trans hlo
  have hGF : 1 ≤ G / F := (le_div_iff₀ hF).mpr (by simpa using hFhi)
  have hGF' : G / F ≤ c⁻¹ := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hF hc).mpr (by simpa only [one_mul, mul_one, mul_comm] using hFlo)
  have he : (f / F) / (g / G) = (f / g) * (G / F) := by field_simp
  rw [he]
  constructor
  · exact hlo.trans (by nlinarith [mul_le_mul_of_nonneg_left hGF hq])
  · have h := mul_le_mul hhi hGF' (div_nonneg hG.le hF.le) zero_le_one
    simpa only [one_mul] using h

theorem normalized_integral_ratio {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hF : 0 < ∫ x, f x ∂μ) (hG : 0 < ∫ x, g x ∂μ)
    {b : ℝ} (hgp : ∀ᵐ x ∂μ, 0 < g x)
    (hb : ∀ᵐ x ∂μ, Real.exp (-b) ≤ f x / g x ∧ f x / g x ≤ 1)
    {x : α} (hgx : 0 < g x)
    (hx : Real.exp (-b) ≤ f x / g x ∧ f x / g x ≤ 1) :
    Real.exp (-b) ≤ (f x / ∫ y, f y ∂μ) / (g x / ∫ y, g y ∂μ) ∧
      (f x / ∫ y, f y ∂μ) / (g x / ∫ y, g y ∂μ) ≤ Real.exp b := by
  have hl : Real.exp (-b) * (∫ x, g x ∂μ) ≤ ∫ x, f x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hg.const_mul _) hf
    filter_upwards [hgp, hb] with x hpx hbx
    exact (le_div_iff₀ hpx).mp hbx.1
  have hu : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
    apply integral_mono_ae hf hg
    filter_upwards [hgp, hb] with x hpx hbx
    simpa only [one_mul] using (div_le_iff₀ hpx).mp hbx.2
  simpa only [Real.exp_neg, inv_inv] using
    normalized_ratio_algebra hgx hF hG (Real.exp_pos (-b)) hx.1 hx.2 hl hu

end HotSpots.DensityComparison
