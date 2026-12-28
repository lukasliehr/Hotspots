import HotSpots.Sobolev.Compactness.ConvexLocalVolume
import HotSpots.Sobolev.Approximation.SobolevConvergence

/-! A local-volume lower bound turns L² Cauchy sequences with a common Lipschitz bound
into uniformly Cauchy sequences, including on the boundary. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

theorem norm_lt_of_l2_small (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K)
    {a : Space d} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    {h : Space d → ℝ} {M : ℝ≥0} (hh : LipschitzOnWith M h (closure K))
    (hi : MemLp h 2 (volume.restrict K)) {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρs : ρ ≤ R + r)
    (hρδ : ρ ≤ δ / (2 * ((M : ℝ) + 1)))
    (hsmall : (∫ y in K, ‖h y‖ ^ 2) <
      (δ / 2) ^ 2 * (localVolumeConstant d r R * ρ ^ d)) :
    ∀ x ∈ closure K, ‖h x‖ < δ := by
  intro x hx
  by_contra! hbad
  let E := K ∩ ball x ρ
  have hE : MeasurableSet E := ho.measurableSet.inter measurableSet_ball
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by simpa using (hb.subset inter_subset_left).measure_lt_top (μ := volume)⟩
  have hrad : (M : ℝ) * ρ ≤ δ / 2 := by
    have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
    have hq := (le_div_iff₀ hden).mp hρδ
    nlinarith [M.coe_nonneg]
  have hlower (y : Space d) (hy : y ∈ E) : δ / 2 ≤ ‖h y‖ := by
    have hd := hh.norm_sub_le hx (subset_closure hy.1)
    have hdist : ‖x - y‖ < ρ := by
      simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hy.2
    have hdiff : ‖h x - h y‖ ≤ δ / 2 :=
      hd.trans ((mul_le_mul_of_nonneg_left hdist.le M.coe_nonneg).trans hrad)
    have ht := norm_le_norm_sub_add (h x) (h y)
    linarith
  have hmono : (δ / 2) ^ 2 * volume.real E ≤ ∫ y in E, ‖h y‖ ^ 2 := by
    have hm := integral_mono_ae (integrable_const ((δ / 2) ^ 2))
      (hi.norm.integrable_sq.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      ((ae_restrict_mem hE).mono fun y hy => by
        have hh := hlower y hy
        nlinarith [norm_nonneg (h y)])
    simpa only [integral_const, smul_eq_mul, mul_comm,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter] using hm
  have hset : (∫ y in E, ‖h y‖ ^ 2) ≤ ∫ y in K, ‖h y‖ ^ 2 :=
    setIntegral_mono_set hi.norm.integrable_sq (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall fun y hy => hy.1)
  have hv := mul_le_mul_of_nonneg_left
    (local_volume_lower ho hc hr hrR hinner houter hx hρ hρs) (sq_nonneg (δ / 2))
  exact (not_lt_of_ge (hv.trans (hmono.trans hset))) hsmall

theorem uniformCauchySeqOn_of_l2_cauchy
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {u : ℕ → Space d → ℝ} {L : ℝ≥0}
    (hu : ∀ n, LipschitzOnWith L (u n) (closure K))
    (hi : ∀ n, MemLp (u n) 2 (volume.restrict K))
    (hseq : CauchySeq (fun n => (hi n).toLp (u n))) :
    UniformCauchySeqOn u atTop (closure K) := by
  obtain ⟨a, ha, r, R, hr, hrR, hinner, houter⟩ := exists_inner_outer_balls ho hb hn
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro δ hδ
  let M : ℝ≥0 := L + L
  let ρ : ℝ := min (R + r) (δ / (2 * ((M : ℝ) + 1)))
  have hρ : 0 < ρ := lt_min (by linarith) (by positivity)
  let q : ℝ := (δ / 2) ^ 2 * (localVolumeConstant d r R * ρ ^ d)
  have hq : 0 < q := mul_pos (sq_pos_of_pos (by positivity))
    (mul_pos (localVolumeConstant_pos hr hrR) (pow_pos hρ _))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq (Real.sqrt q) (Real.sqrt_pos.mpr hq)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have hdist := hN m hm n hn
  have hsquare : ‖(hi m).toLp (u m) - (hi n).toLp (u n)‖ ^ 2 < q := by
    rw [dist_eq_norm] at hdist
    nlinarith [Real.sq_sqrt hq.le, norm_nonneg ((hi m).toLp (u m) - (hi n).toLp (u n))]
  rw [Sobolev.norm_toLp_sub_sq] at hsquare
  have hresult := norm_lt_of_l2_small ho hb hc hr hrR hinner houter
    ((hu m).sub (hu n)) ((hi m).sub (hi n)) hδ hρ
    (min_le_left _ _) (min_le_right _ _) hsquare x hx
  simpa only [dist_eq_norm, Pi.sub_apply] using hresult

theorem exists_uniform_lipschitz_limit
    {u : ℕ → Space d → ℝ} {L : ℝ≥0}
    (hu : ∀ n, LipschitzOnWith L (u n) (closure K))
    (hc : UniformCauchySeqOn u atTop (closure K)) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure K) ∧
      TendstoUniformlyOn u F atTop (closure K) := by
  let F : Space d → ℝ := fun x => limUnder atTop (fun n => u n x)
  have hlim (x : Space d) (hx : x ∈ closure K) :
      Tendsto (fun n => u n x) atTop (𝓝 (F x)) := (hc.cauchySeq hx).tendsto_limUnder
  refine ⟨F, ?_, hc.tendstoUniformlyOn_of_tendsto hlim⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact le_of_tendsto ((hlim x hx).dist (hlim y hy))
    (Eventually.of_forall fun n => (hu n).dist_le_mul x hx y hy)

end HotSpots.ConvexDomain
