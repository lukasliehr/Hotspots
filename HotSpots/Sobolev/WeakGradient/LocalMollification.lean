import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-!
# Local mollification of the original weak pairs

The zero extension is used only as an integrable function. The gradient
formula below tests strictly inside the domain and asserts no weak derivative
for the zero extension across its boundary.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Convolution ContDiff Topology

namespace HotSpots.Mollification

variable {d : ℕ} {K : Set (Space d)}

theorem zeroExtension_memLp {f : Space d → ℝ} (hK : MeasurableSet K)
    (hf : MemLp f 2 (volume.restrict K)) : MemLp (K.indicator f) 2 volume :=
  (memLp_indicator_iff_restrict hK).mpr hf

def mollify (K : Set (Space d)) (ρ f : Space d → ℝ) : Space d → ℝ :=
  K.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ

theorem mollify_integral (hK : MeasurableSet K) (ρ f : Space d → ℝ) (x : Space d) :
    mollify K ρ f x = ∫ y in K, f y * ρ (x - y) := by
  rw [mollify, convolution_def, ← integral_indicator hK]
  congr 1
  funext y
  by_cases hy : y ∈ K <;> simp [hy]

theorem mollify_contDiff (hK : MeasurableSet K) {ρ f : Space d → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) : ContDiff ℝ ∞ (mollify K ρ f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    ((zeroExtension_memLp hK hf).locallyIntegrable (by norm_num)) hρ

theorem mollify_fderiv_apply (hK : MeasurableSet K) {ρ f : Space d → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (x v : Space d) :
    (fderiv ℝ (mollify K ρ f) x) v = ∫ y in K, f y * (fderiv ℝ ρ (x - y)) v := by
  have hfL := (zeroExtension_memLp hK hf).locallyIntegrable (by norm_num)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hfL hρ1 x
  change (fderiv ℝ (K.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ) x) v = _
  rw [hd.fderiv, convolution_precompR_apply _ hfL (hc.fderiv ℝ)
    (hρ1.continuous_fderiv one_ne_zero), convolution_def, ← integral_indicator hK]
  congr 1
  funext y
  by_cases hy : y ∈ K <;> simp [hy]

theorem translated_kernel_fderiv {ρ : Space d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x y v : Space d) :
    (fderiv ℝ (fun z => ρ (x - z)) y) v = -(fderiv ℝ ρ (x - y) v) := by
  have hd := (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  simpa [Function.comp_def] using congrArg (fun A : Space d →L[ℝ] ℝ => A v) hd.fderiv

/-- Transfer the derivative to the given weak gradient using an admissible interior test. -/
theorem mollify_fderiv_weak (hK : MeasurableSet K) {ρ f : Space d → ℝ}
    {G : Space d → Space d} (hf : HasH1Gradient K f G) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (x v : Space d)
    (hs : tsupport (fun y => ρ (x - y)) ⊆ K) :
    (fderiv ℝ (mollify K ρ f) x) v = ∫ y in K, inner ℝ (G y) v * ρ (x - y) := by
  have ht : ContDiff ℝ ∞ (fun y => ρ (x - y)) :=
    hρ.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport (fun y => ρ (x - y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have hw := hf.2.2 (fun y => ρ (x - y)) ht htc hs v
  simp only [translated_kernel_fderiv hρ, mul_neg, integral_neg] at hw
  rw [mollify_fderiv_apply hK hf.1 hρ hc]
  exact neg_injective hw

theorem mollify_fderiv_zero (hK : MeasurableSet K) {ρ f : Space d → ℝ}
    (hf : HasH1Gradient K f (fun _ => 0)) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (x : Space d)
    (hs : tsupport (fun y => ρ (x - y)) ⊆ K) :
    fderiv ℝ (mollify K ρ f) x = 0 := by
  ext v
  rw [mollify_fderiv_weak hK hf hρ hc x v hs]
  simp

theorem translated_kernel_support {ρ : Space d → ℝ} {δ : ℝ}
    (hs : tsupport ρ ⊆ closedBall (0 : Space d) δ) (x : Space d) :
    tsupport (fun y => ρ (x - y)) ⊆ closedBall x δ := by
  intro y hy
  have hp := tsupport_comp_subset_preimage ρ (continuous_const.sub continuous_id) hy
  have hb := hs hp
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  simpa only [mem_closedBall, dist_zero_right, Pi.sub_apply, id_eq] using hb

theorem translated_kernel_support_in_ball {ρ : Space d → ℝ} {δ r : ℝ} {a x : Space d}
    (hs : tsupport ρ ⊆ closedBall (0 : Space d) δ) (hδ : δ < r)
    (hx : x ∈ ball a r) : tsupport (fun y => ρ (x - y)) ⊆ ball a (2 * r) := by
  intro y hy
  have hyx : dist y x ≤ δ := translated_kernel_support hs x hy
  have hxa : dist x a < r := hx
  change dist y a < 2 * r
  calc
    dist y a ≤ dist y x + dist x a := dist_triangle y x a
    _ < 2 * r := by linarith

theorem mollify_eq_on_ball (hK : MeasurableSet K) {ρ f : Space d → ℝ}
    (hf : HasH1Gradient K f (fun _ => 0)) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {a x y : Space d} {δ r : ℝ}
    (hball : ball a (2 * r) ⊆ K) (hs : tsupport ρ ⊆ closedBall (0 : Space d) δ)
    (hδ : δ < r) (hx : x ∈ ball a r) (hy : y ∈ ball a r) :
    mollify K ρ f x = mollify K ρ f y := by
  apply isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball a r).isPreconnected
    ((mollify_contDiff hK hf.1 hρ hc).differentiable (by simp)).differentiableOn
    (fun z hz => mollify_fderiv_zero hK hf hρ hc z
      ((translated_kernel_support_in_ball hs hδ hz).trans hball)) hx hy

def bump (d : ℕ) (n : ℕ) : ContDiffBump (0 : Space d) where
  rIn := ((1 / 2 : ℝ) ^ n) / 2
  rOut := (1 / 2 : ℝ) ^ n
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith

theorem bump_rOut_tendsto (d : ℕ) :
    Tendsto (fun n => (bump d n).rOut) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem ae_mollify_tendsto (hK : MeasurableSet K) {f : Space d → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) :
    ∀ᵐ x ∂volume, Tendsto (fun n => mollify K ((bump d n).normed volume) f x)
      atTop (𝓝 (K.indicator f x)) := by
  have hbound : ∀ᶠ n in atTop, (bump d n).rOut ≤ 2 * (bump d n).rIn :=
    Eventually.of_forall fun n => by
      change (1 / 2 : ℝ) ^ n ≤ 2 * ((1 / 2 : ℝ) ^ n / 2)
      linarith
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (bump_rOut_tendsto d) hbound ((zeroExtension_memLp hK hf).locallyIntegrable (by norm_num))
  filter_upwards [h] with x hx
  convert hx using 1
  funext n
  rw [mollify, convolution_def, convolution_eq_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_comm _ _

end HotSpots.Mollification
