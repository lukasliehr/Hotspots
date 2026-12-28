import HotSpots.Sobolev.Approximation.AffineMeasure

/-! Strong continuity of affine pullback on the restricted L² space. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology BoundedContinuousFunction

namespace HotSpots.ConvexDomain

theorem integral_sq_triangle {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g h : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (∫ x, ‖f x - h x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖g x - h x‖ ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have hgh : Integrable (fun x => ‖g x - h x‖ ^ 2) μ := (hg.sub hh).norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hfg.const_mul 2) (hgh.const_mul 2)]
  apply integral_mono (hf.sub hh).norm.integrable_sq
    (((hf.sub hg).norm.integrable_sq.const_mul 2).add ((hg.sub hh).norm.integrable_sq.const_mul 2))
  intro x
  have hn : ‖f x - h x‖ ≤ ‖f x - g x‖ + ‖g x - h x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hs := sq_le_sq₀ (norm_nonneg (f x - h x))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hn
  dsimp only [Pi.add_apply, Pi.sub_apply]
  nlinarith [sq_nonneg (‖f x - g x‖ - ‖g x - h x‖)]

variable {d : ℕ} {K : Set (Space d)}

theorem jacobian_tendsto_one (d : ℕ) : Tendsto (jacobian d) (𝓝 1) (𝓝 1) := by
  have hi : ContinuousAt (fun t : ℝ => |(t ^ d)⁻¹|) 1 :=
    ((continuousAt_id.pow d).inv₀ (by simp)).abs
  change Tendsto (fun t : ℝ => |(t ^ d)⁻¹|) (𝓝 1) (𝓝 1)
  simpa only [one_pow, inv_one, abs_one] using hi.tendsto

theorem homothety_point_tendsto (a x : Space d) :
    Tendsto (fun t => homothety a t x) (𝓝 1) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ => homothety a t x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa [homothety] using hc.tendsto 1

theorem boundedContinuous_error_tendsto {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure (volume.restrict K)] (a : Space d) (g : Space d →ᵇ E) :
    Tendsto (fun t => ∫ x in K, ‖g (homothety a t x) - g x‖ ^ 2) (𝓝 1) (𝓝 0) := by
  have hs (t : ℝ) : AEStronglyMeasurable (fun x => ‖g (homothety a t x) - g x‖ ^ 2)
      (volume.restrict K) :=
    (((g.continuous.comp (homothety_continuous a t)).sub g.continuous).norm.pow 2).aestronglyMeasurable
  have hb (t : ℝ) (x : Space d) : ‖‖g (homothety a t x) - g x‖ ^ 2‖ ≤ (2 * ‖g‖) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : ‖g (homothety a t x) - g x‖ ≤ 2 * ‖g‖ := by
      calc
        _ ≤ ‖g (homothety a t x)‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  have hl (x : Space d) : Tendsto (fun t => ‖g (homothety a t x) - g x‖ ^ 2) (𝓝 1) (𝓝 0) := by
    simpa using (((g.continuous.tendsto x).comp (homothety_point_tendsto a x)).sub (show Tendsto (fun _ : ℝ => g x) (𝓝 1) (𝓝 (g x)) from tendsto_const_nhds)).norm.pow 2
  simpa using tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict K) (f := fun _ => (0 : ℝ)) (fun _ => (2 * ‖g‖) ^ 2)
    (Eventually.of_forall hs) (Eventually.of_forall fun t => Eventually.of_forall (hb t))
    (integrable_const _) (Eventually.of_forall hl)

theorem affine_error_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Space d) {t : ℝ} (ht : t ≠ 0) (hpres : MapsTo (homothety a t) K K)
    {f g : Space d → E} (hf : MemLp f 2 (volume.restrict K))
    (hg : MemLp g 2 (volume.restrict K)) :
    (∫ x in K, ‖f (homothety a t x) - f x‖ ^ 2) ≤
      (2 * jacobian d t + 4) * (∫ x in K, ‖f x - g x‖ ^ 2) +
      4 * (∫ x in K, ‖g (homothety a t x) - g x‖ ^ 2) := by
  have hfc := memLp_homothety a ht hpres hf
  have hgc := memLp_homothety a ht hpres hg
  have h1 := integral_sq_triangle hfc hgc hf
  have h2 := integral_sq_triangle hgc hg hf
  have h3 := integral_sq_homothety_le a ht hpres (hf.sub hg)
  have hrev : (∫ x in K, ‖g x - f x‖ ^ 2) = ∫ x in K, ‖f x - g x‖ ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev _ _)
  simp only [Function.comp_apply, Pi.sub_apply] at h1 h2 h3
  rw [hrev] at h2
  linarith

/-- Strong L² continuity from below whenever the affine maps preserve the measured set. -/
theorem homothety_error_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure (volume.restrict K)] (a : Space d)
    (hpres : ∀ t : ℝ, 0 < t → t ≤ 1 → MapsTo (homothety a t) K K)
    {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    Tendsto (fun t => ∫ x in K, ‖f (homothety a t x) - f x‖ ^ 2) (𝓝[≤] (1 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict K) := by simpa using hf
  obtain ⟨g, happrox, hg'⟩ := hf'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < ε / 16)
  have hg : MemLp g 2 (volume.restrict K) := by simpa using hg'
  have ha : (∫ x in K, ‖f x - g x‖ ^ 2) ≤ ε / 16 := by simpa using happrox
  have hc : ∀ᶠ t in 𝓝[≤] (1 : ℝ), (∫ x in K, ‖g (homothety a t x) - g x‖ ^ 2) < ε / 8 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((boundedContinuous_error_tendsto a g).eventually (gt_mem_nhds (by positivity)))
  have hj : ∀ᶠ t in 𝓝[≤] (1 : ℝ), jacobian d t < 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((jacobian_tendsto_one d).eventually (gt_mem_nhds (by norm_num)))
  have hp : ∀ᶠ t in 𝓝[≤] (1 : ℝ), 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hc, hj, hp, self_mem_nhdsWithin] with t hct hjt hpt ht1
  have he := affine_error_estimate a hpt.ne' (hpres t hpt ht1) hf hg
  have hn : 0 ≤ ∫ x in K, ‖f x - g x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hnonneg : 0 ≤ ∫ x in K, ‖f (homothety a t x) - f x‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  nlinarith

theorem convex_homothety_error_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure (volume.restrict K)] (hc : Convex ℝ K)
    {a : Space d} (ha : a ∈ K) {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    Tendsto (fun t => ∫ x in K, ‖f (homothety a t x) - f x‖ ^ 2) (𝓝[≤] (1 : ℝ)) (𝓝 0) :=
  homothety_error_tendsto a (fun _t ht ht1 _x hx => homothety_mem hc ha hx ht.le ht1) hf

end HotSpots.ConvexDomain
