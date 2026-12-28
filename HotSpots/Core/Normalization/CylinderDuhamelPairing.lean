import HotSpots.Heat.Comparison.ActualMixedDuhamel
import HotSpots.Core.SpectralGap.ProbabilityOrthogonality

/-! Pairing the actual stationary Duhamel identity with a nonnegative L2 density. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixedHeat_integrand_continuous (μ : ℝ) (f : ScalarL2 W) :
    Continuous (fun t : ℝ => Real.exp (μ * t) • mixedHeat hA ho hb hc hn W t.toNNReal f) :=
  Spectral.heatIntegrand_continuous (mixedSpectrum hA ho hb hc hn W).basis
    (mixedValue hA ho hb hc hn W)
    (fun i => (mixed_ground_positive hA ho hb hc hn W).le.trans
      (mixedValue_monotone hA ho hb hc hn W (Nat.zero_le i))) μ f

theorem mixedHeat_stationary_pairing_bound (μ M c B₀ : ℝ)
    (hM : 0 ≤ M) (hμ : μ ≤ M) (hc0 : 0 ≤ c) (hB : 0 ≤ B₀)
    (u : mixedSpace hA ho hb hc hn W) (R ρ G : ScalarL2 W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = inner ℝ (μ • scalarMap W u.val - R) (scalarMap W v.val))
    (hρ : ∀ᵐ z ∂W.measure, 0 ≤ ρ z) (hR : ∀ᵐ z ∂W.measure, R z ≤ c * G z)
    {t : ℝ} (ht : 0 ≤ t)
    (hpair : ∀ s ∈ Icc (0 : ℝ) t, inner ℝ ρ (mixedHeat hA ho hb hc hn W s.toNNReal G) ≤ B₀) :
    inner ℝ ρ (Real.exp (μ * t) • mixedHeat hA ho hb hc hn W t.toNNReal (scalarMap W u.val) - scalarMap W u.val) ≤
      t * (c * Real.exp (M * t) * B₀) := by
  have hsm : ∀ᵐ z ∂W.measure, R z ≤ (c • G) z := by
    filter_upwards [hR, Lp.coeFn_smul c G] with z hz he
    simpa only [he, Pi.smul_apply, smul_eq_mul] using hz
  have hbound : ∀ s ∈ Icc (0 : ℝ) t,
      inner ℝ ρ (Real.exp (μ * s) • mixedHeat hA ho hb hc hn W s.toNNReal R) ≤
        c * Real.exp (M * t) * B₀ := by
    intro s hs
    let T := mixedHeat hA ho hb hc hn W s.toNNReal
    have hord := mixedHeat_order hA ho hb hc hn W s.toNNReal R (c • G) hsm
    change ∀ᵐ z ∂W.measure, T R z ≤ T (c • G) z at hord
    rw [map_smul] at hord
    have hdiff : ∀ᵐ z ∂W.measure, 0 ≤ (c • T G - T R) z := by
      filter_upwards [hord, Lp.coeFn_sub (c • T G) (T R)] with z hz he
      rw [he, Pi.sub_apply]
      exact sub_nonneg.mpr hz
    have hinner := OrderL2.inner_nonneg ρ (c • T G - T R) hρ hdiff
    rw [inner_sub_right, real_inner_smul_right] at hinner
    have hval : inner ℝ ρ (T R) ≤ c * B₀ :=
      (sub_nonneg.mp hinner).trans (mul_le_mul_of_nonneg_left (hpair s hs) hc0)
    have hexp : Real.exp (μ * s) ≤ Real.exp (M * t) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right hμ hs.1).trans (mul_le_mul_of_nonneg_left hs.2 hM)
    rw [real_inner_smul_right]
    calc
      _ ≤ Real.exp (μ * s) * (c * B₀) := mul_le_mul_of_nonneg_left hval (Real.exp_pos _).le
      _ ≤ Real.exp (M * t) * (c * B₀) := mul_le_mul_of_nonneg_right hexp (mul_nonneg hc0 hB)
      _ = _ := by ring
  rw [mixedHeat_stationary_duhamel hA ho hb hc hn W μ u R hu ht]
  have hcont := mixedHeat_integrand_continuous hA ho hb hc hn W μ R
  have hcomm := (innerSL ℝ ρ).intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 t)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have hh := intervalIntegral.integral_mono_on (μ := volume) ht
    (((innerSL ℝ ρ).continuous.comp hcont).intervalIntegrable (μ := volume) 0 t)
    ((continuous_const : Continuous (fun _ : ℝ => c * Real.exp (M * t) * B₀)).intervalIntegrable (μ := volume) 0 t) hbound
  simpa only [Function.comp_apply, innerSL_apply_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hh

end HotSpots.Cylinder
