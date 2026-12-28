import HotSpots.Wings.SpectralLimit.WingCorePairings
import HotSpots.Core.Interval.SpectralVariance

/-! Strong core limits preserve full probability pairings and means under wing confinement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n)) [IsProbabilityMeasure V.measure]
  {a : ℝ} (ha : 0 < a)
  (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
  (he : ∀ z, E (Cylinder.reflection n z) = E z)
  (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
  {ι : Type*} {l : Filter ι} (e : ι → ℝ) (heℓ : Tendsto e l atTop)

include ha hscale he hP heℓ

theorem core_pairing_tendsto (F G : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hF : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0))
    (hG : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (G i) (outerDomain n m)) l (𝓝 0))
    {L : ℝ} (hp : Tendsto (fun i => ∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z *
      scalarMap (weight hc hm hM hn hE (e i)) (G i) z ∂probability hc hm hM hn hE (e i)) l (𝓝 L)) :
    Tendsto (fun i => inner ℝ (scalarMap V (coreRestriction hc hm hM hn hE V (e i) (F i)))
      (scalarMap V (coreRestriction hc hm hM hn hE V (e i) (G i)))) l (𝓝 L) := by
  have hZ := (normalization_tendsto hc hm hM hn hE he hP).comp heℓ
  rw [core_scale_eq_normalization V hscale] at hZ
  have hout := outer_cross_tendsto_zero hc hm hM hn hE e F G hF hG
  have ht := ((hp.mul hZ).sub hout).div_const a
  rw [sub_zero, mul_div_cancel_right₀ _ ha.ne'] at ht
  apply ht.congr
  intro i
  simp only [Function.comp_apply]
  exact (div_eq_iff ha.ne').mpr ((core_pairing_split hc hm hM hn hE V (e i) hscale hP (F i) (G i)).symm.trans (mul_comm _ _))

theorem core_mean_tendsto (F : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hF : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0))
    {L : ℝ} (hp : Tendsto (fun i => ∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z
      ∂probability hc hm hM hn hE (e i)) l (𝓝 L)) :
    Tendsto (fun i => ∫ z, scalarMap V (coreRestriction hc hm hM hn hE V (e i) (F i)) z ∂V.measure) l (𝓝 L) := by
  have hZ := (normalization_tendsto hc hm hM hn hE he hP).comp heℓ
  rw [core_scale_eq_normalization V hscale] at hZ
  have hout := outer_mean_tendsto_zero hc hm hM hn hE e heℓ he hP F hF
  have ht := ((hp.mul hZ).sub hout).div_const a
  rw [sub_zero, mul_div_cancel_right₀ _ ha.ne'] at ht
  apply ht.congr
  intro i
  simp only [Function.comp_apply]
  exact (div_eq_iff ha.ne').mpr ((core_mean_split hc hm hM hn hE V (e i) hscale hP (F i)).symm.trans (mul_comm _ _))

theorem core_limit_pairing [NeBot l] (F G : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hF : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0))
    (hG : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (G i) (outerDomain n m)) l (𝓝 0))
    {L : ℝ} (hp : Tendsto (fun i => ∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z *
      scalarMap (weight hc hm hM hn hE (e i)) (G i) z ∂probability hc hm hM hn hE (e i)) l (𝓝 L))
    {f g : graph V}
    (hf : Tendsto (fun i => scalarMap V (coreRestriction hc hm hM hn hE V (e i) (F i))) l (𝓝 (scalarMap V f)))
    (hg : Tendsto (fun i => scalarMap V (coreRestriction hc hm hM hn hE V (e i) (G i))) l (𝓝 (scalarMap V g))) :
    inner ℝ (scalarMap V f) (scalarMap V g) = L :=
  tendsto_nhds_unique (hf.inner hg) (core_pairing_tendsto hc hm hM hn hE V ha hscale he hP e heℓ F G hF hG hp)

theorem core_limit_mean [NeBot l] (F : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hF : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0))
    {L : ℝ} (hp : Tendsto (fun i => ∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z
      ∂probability hc hm hM hn hE (e i)) l (𝓝 L))
    {f : graph V}
    (hf : Tendsto (fun i => scalarMap V (coreRestriction hc hm hM hn hE V (e i) (F i))) l (𝓝 (scalarMap V f))) :
    (∫ z, scalarMap V f z ∂V.measure) = L := by
  have ht := Tendsto.inner (𝕜 := ℝ) hf (tendsto_const_nhds (x := FiniteMean.oneL2 V.measure))
  simp only [FiniteMean.inner_oneL2] at ht
  exact tendsto_nhds_unique ht (core_mean_tendsto hc hm hM hn hE V ha hscale he hP e heℓ F hF hp)

theorem core_limit_unit [NeBot l] (F : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hF : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0))
    (hunit : ∀ i, (∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z ^ 2
      ∂probability hc hm hM hn hE (e i)) = 1)
    {f : graph V}
    (hf : Tendsto (fun i => scalarMap V (coreRestriction hc hm hM hn hE V (e i) (F i))) l (𝓝 (scalarMap V f))) :
    ‖scalarMap V f‖ = 1 := by
  have hp : Tendsto (fun i => ∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z *
      scalarMap (weight hc hm hM hn hE (e i)) (F i) z ∂probability hc hm hM hn hE (e i)) l (𝓝 1) := by
    simpa only [← pow_two, hunit] using (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1))
  have hh := core_limit_pairing hc hm hM hn hE V ha hscale he hP e heℓ F F hF hF hp hf hf
  rw [real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (scalarMap V f)]

end HotSpots.Wing
