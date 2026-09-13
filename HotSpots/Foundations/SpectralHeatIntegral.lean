import HotSpots.Foundations.SpectralHeatDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite Bochner heat integrals and their exact resolvent remainder,
proved coefficient by coefficient in a genuine Hilbert basis. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (hlam : ∀ i, 0 ≤ lam i)

def finiteHeatIntegral (μ : ℝ) (f : H) (L : ℝ) : H :=
  ∫ t in (0 : ℝ)..L, Real.exp (μ * t) • heat b lam hlam t.toNNReal f

theorem heatIntegrand_continuous (μ : ℝ) (f : H) :
    Continuous (fun t : ℝ => Real.exp (μ * t) • heat b lam hlam t.toNNReal f) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((heat_continuous b lam hlam f).comp continuous_real_toNNReal)

theorem finiteHeatIntegral_inner (μ : ℝ) (f h : H) (L : ℝ) :
    inner ℝ (finiteHeatIntegral b lam hlam μ f L) h =
      ∫ t in (0 : ℝ)..L, inner ℝ (Real.exp (μ * t) • heat b lam hlam t.toNNReal f) h := by
  have hi := (innerSL ℝ h).intervalIntegral_comp_comm
    ((heatIntegrand_continuous b lam hlam μ f).intervalIntegrable (μ := volume) 0 L)
  simpa only [innerSL_apply_apply, real_inner_comm, finiteHeatIntegral] using hi.symm

theorem integral_exp_linear (c L : ℝ) (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..L, Real.exp (c * t)) = (Real.exp (c * L) - 1) / c := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, div_eq_mul_inv]
  ring

theorem finiteHeatIntegral_coefficient (μ : ℝ) (f : H) {L : ℝ} (hL : 0 ≤ L)
    (i : ℕ) (hgap : μ < lam i) :
    inner ℝ (finiteHeatIntegral b lam hlam μ f L) (b i) =
      ((1 - Real.exp (-(lam i - μ) * L)) / (lam i - μ)) * inner ℝ f (b i) := by
  rw [finiteHeatIntegral_inner]
  have he : (∫ t in (0 : ℝ)..L,
      inner ℝ (Real.exp (μ * t) • heat b lam hlam t.toNNReal f) (b i)) =
      ∫ t in (0 : ℝ)..L, Real.exp ((μ - lam i) * t) * inner ℝ f (b i) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (uIcc_of_le hL ▸ ht).1
    dsimp only
    rw [real_inner_smul_left, heat_inner, heatFactor, Real.coe_toNNReal t ht0,
      ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he, intervalIntegral.integral_mul_const,
    integral_exp_linear _ _ (sub_ne_zero.mpr hgap.ne)]
  have hc : μ - lam i = -(lam i - μ) := by ring
  rw [hc]
  congr 1
  field_simp
  ring

theorem finiteHeatIntegral_remainder (μ : ℝ) (f r : H) {L : ℝ} (hL : 0 ≤ L)
    (hgap : ∀ i, μ < lam i)
    (hr : ∀ i, (lam i - μ) * inner ℝ r (b i) = inner ℝ f (b i)) :
    r - finiteHeatIntegral b lam hlam μ f L =
      Real.exp (μ * L) • heat b lam hlam L.toNNReal r := by
  apply basis_ext b
  intro i
  rw [inner_sub_left, finiteHeatIntegral_coefficient b lam hlam μ f hL i (hgap i),
    real_inner_smul_left, heat_inner, heatFactor, Real.coe_toNNReal L hL,
    ← mul_assoc, ← Real.exp_add]
  have hexp : μ * L + -lam i * L = -(lam i - μ) * L := by ring
  rw [hexp, ← hr i]
  field_simp [(sub_pos.mpr (hgap i)).ne']
  ring

theorem finiteHeatIntegral_remainder_norm (μ κ : ℝ) (f r : H) {L : ℝ} (hL : 0 ≤ L)
    (hgap : μ < κ) (hlower : ∀ i, κ ≤ lam i)
    (hr : ∀ i, (lam i - μ) * inner ℝ r (b i) = inner ℝ f (b i)) :
    ‖r - finiteHeatIntegral b lam hlam μ f L‖ ≤ Real.exp (-(κ - μ) * L) * ‖r‖ := by
  rw [finiteHeatIntegral_remainder b lam hlam μ f r hL (fun i => hgap.trans_le (hlower i)) hr,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (μ * L) * (heatFactor κ L.toNNReal * ‖r‖) :=
      mul_le_mul_of_nonneg_left (heat_norm_le_of_lower_bound b lam hlam hlower L.toNNReal r)
        (Real.exp_pos _).le
    _ = Real.exp (-(κ - μ) * L) * ‖r‖ := by
      rw [heatFactor, Real.coe_toNNReal L hL, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring

end HotSpots.Spectral
