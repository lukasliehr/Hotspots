import HotSpots.Sobolev.Calculus.LocalC1Multiplier
import HotSpots.Core.SpectralGap.ConditionalParameterGradients

/-! Square-root density multipliers have the exact logarithmic-gradient
formula and the bounds needed for the actual weak product rule. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.DensityChange

variable {d : ℕ} {K : Set (Space d)} {h : Space d → ℝ}

theorem gradient_sqrt_log {x : Space d} (hh : DifferentiableAt ℝ h x) (hp : 0 < h x) :
    gradient (fun y => Real.sqrt (h y)) x =
      ((1 / 2 : ℝ) * Real.sqrt (h x)) • gradient (fun y => Real.log (h y)) x := by
  rw [ConditionalKernel.scalar_gradient_chain (Real.hasDerivAt_sqrt hp.ne') hh,
    ConditionalKernel.scalar_gradient_chain (Real.hasDerivAt_log hp.ne') hh, smul_smul]
  congr 1
  have hs := Real.sq_sqrt hp.le
  have hsp : Real.sqrt (h x) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  nlinarith

theorem sqrt_gradient_bound (ho : IsOpen K) (hh : ContDiffOn ℝ 1 h K)
    (hp : ∀ x ∈ K, 0 < h x) {δ : ℝ} (_hδ : 0 ≤ δ)
    (hg : ∀ x ∈ K, ‖gradient (fun y => Real.log (h y)) x‖ ≤ δ) {x : Space d} (hx : x ∈ K) :
    ‖gradient (fun y => Real.sqrt (h y)) x‖ ≤ δ / 2 * Real.sqrt (h x) := by
  rw [gradient_sqrt_log ((hh.differentiableOn (by norm_num) x hx).differentiableAt (ho.mem_nhds hx)) (hp x hx),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1 / 2 : ℝ) * Real.sqrt (h x)) * δ := mul_le_mul_of_nonneg_left (hg x hx) (by positivity)
    _ = _ := by ring

theorem sqrt_hasWeightedH1Gradient (W : WeightedSobolev.Weight K) [IsFiniteMeasure (volume.restrict K)]
    (ho : IsOpen K) (hK : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hh : ContDiffOn ℝ 1 h K) (hp : ∀ x ∈ K, 0 < h x) {M δ : ℝ}
    (hu : ∀ x ∈ K, h x ≤ M) (hδ : 0 ≤ δ)
    (hg : ∀ x ∈ K, ‖gradient (fun y => Real.log (h y)) x‖ ≤ δ) :
    WeightedSobolev.HasWeightedH1Gradient W (fun x => Real.sqrt (h x))
      (gradient (fun x => Real.sqrt (h x))) := by
  apply WeightedSobolev.c1_hasWeightedH1Gradient W ho hK hc hn (hh.sqrt (fun x hx => (hp x hx).ne'))
    (C := Real.sqrt M) (D := δ / 2 * Real.sqrt M)
  · apply W.ae_iff.mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hu x hx)
  · apply W.ae_iff.mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact (sqrt_gradient_bound ho hh hp hδ hg hx).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu x hx)) (by positivity))

theorem sqrt_mul_hasWeightedH1Gradient (W : WeightedSobolev.Weight K)
    (ho : IsOpen K) (hK : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hh : ContDiffOn ℝ 1 h K) (hp : ∀ x ∈ K, 0 < h x) {M δ : ℝ}
    (hu : ∀ x ∈ K, h x ≤ M) (hδ : 0 ≤ δ)
    (hg : ∀ x ∈ K, ‖gradient (fun y => Real.log (h y)) x‖ ≤ δ)
    {F : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K F G) :
    WeightedSobolev.HasWeightedH1Gradient W (fun x => Real.sqrt (h x) * F x)
      (fun x => Real.sqrt (h x) • G x + F x • gradient (fun y => Real.sqrt (h y)) x) := by
  apply ((WeightedSobolev.hasWeightedH1Gradient_iff W).mpr hf).c1_mul W ho hK hc hn
    (hh.sqrt (fun x hx => (hp x hx).ne')) (C := Real.sqrt M) (D := δ / 2 * Real.sqrt M)
  · apply W.ae_iff.mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hu x hx)
  · apply W.ae_iff.mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact (sqrt_gradient_bound ho hh hp hδ hg hx).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu x hx)) (by positivity))

end HotSpots.DensityChange
