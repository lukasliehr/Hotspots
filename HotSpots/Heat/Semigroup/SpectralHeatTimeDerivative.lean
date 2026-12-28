import HotSpots.Heat.Continuity.NeumannHeatJets

/-! Strong positive-time differentiation of every constructed compact-form heat. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (hμ : ∀ i, 0 ≤ μ i)

/-- The positive spectral generator applied after time `t`. -/
def generatorOutput (t : ℝ) (f : H) : H := -l2HeatJet b μ 1 t f

include hμ in
theorem generatorOutput_inner {t : ℝ} (ht : 0 < t) (f : H) (i : ℕ) :
    inner ℝ (generatorOutput b μ t f) (b i) =
      μ i * Real.exp (-μ i * t) * inner ℝ f (b i) := by
  unfold generatorOutput
  rw [inner_neg_left, l2HeatJet_inner b μ hμ 1 ht]
  simp only [heatJetFactor, pow_one]
  ring_nf

theorem heatJetFactor_one_sharp {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    |heatJetFactor 1 z t| ≤ (Real.exp 1 * t)⁻¹ := by
  have hm := Real.mul_exp_neg_le_exp_neg_one (t * z)
  have hdiv : z * Real.exp (-t * z) ≤ Real.exp (-1) / t := by
    apply (le_div_iff₀ ht).mpr
    calc
      z * Real.exp (-t * z) * t = (t * z) * Real.exp (-(t * z)) := by
        rw [neg_mul]
        ring
      _ ≤ Real.exp (-1) := hm
  have hrhs : Real.exp (-1) / t = (Real.exp 1 * t)⁻¹ := by
    rw [Real.exp_neg]
    field_simp
  simpa only [heatJetFactor, pow_one, abs_mul, abs_neg, abs_of_nonneg hz,
    abs_of_pos (Real.exp_pos _)] using hdiv.trans_eq hrhs

include hμ in
theorem generatorOutput_norm_le {t : ℝ} (ht : 0 < t) (f : H) :
    ‖generatorOutput b μ t f‖ ≤ (Real.exp 1 * t)⁻¹ * ‖f‖ := by
  let C : ℝ := (Real.exp 1 * t)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfactor : ∀ i, |heatJetFactor 1 (μ i) t| ≤ C :=
    fun i => heatJetFactor_one_sharp (hμ i) ht
  have heq : generatorOutput b μ t f =
      -(diagonal (fun i => heatJetFactor 1 (μ i) t) C hC hfactor b f) := by
    unfold generatorOutput
    congr 1
    apply basis_ext b
    intro i
    rw [l2HeatJet_inner b μ hμ 1 ht, diagonal_inner]
  rw [heq, norm_neg]
  exact diagonal_norm_le _ C hC hfactor b f

include hμ in
theorem heatOutput_hasDerivAt {t : ℝ} (ht : 0 < t) (f : H) :
    HasDerivAt (fun r => l2HeatJet b μ 0 r f) (-generatorOutput b μ t f) t := by
  simpa only [generatorOutput, neg_neg] using l2HeatJet_deriv b μ hμ 0 ht f

include hμ in
theorem generatorOutput_continuousOn (f : H) :
    ContinuousOn (fun t => generatorOutput b μ t f) (Ioi 0) := by
  intro t ht
  exact ((l2HeatJet_deriv b μ hμ 1 ht f).continuousAt.neg).continuousWithinAt

end HotSpots.Spectral

namespace HotSpots.Variational

open Spectral

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hJ : ‖J‖ ≤ 1)

/-- The positive-time spectral curve is the actual compact-form heat output. -/
theorem l2HeatJet_zero_eq_heatOperator {t : ℝ} (ht : 0 < t) (f : H) :
    l2HeatJet s.basis (formValue J s) 0 t f =
      heatOperator J s hJ ⟨t, ht.le⟩ f :=
  l2HeatJet_zero _ _ (formValue_nonneg J s hJ) ht f

include hJ in
/-- The strong derivative pairs with every actual form test as minus the form energy. -/
theorem heatOutput_derivative_weak {t : ℝ} (ht : 0 < t) (f : H) (v : V) :
    inner ℝ (-generatorOutput s.basis (formValue J s) t f) (J v) =
      -energy J (heatJetLift J s 0 t f) v := by
  have hw := heatJetLift_weak J s hJ 0 ht f v
  simp only [generatorOutput, neg_neg]
  linarith

/-- The form lift in the weak identity is the unique lift of the actual heat. -/
theorem heatOutput_lift_eq_actual (hi : Function.Injective J) {t : ℝ} (ht : 0 < t) (f : H) :
    heatJetLift J s 0 t f = heatLift J s hJ hi ⟨t, ht.le⟩ (by simpa) f :=
  heatJetLift_zero J s hJ hi ⟨t, ht.le⟩ (by simpa) f

end HotSpots.Variational
