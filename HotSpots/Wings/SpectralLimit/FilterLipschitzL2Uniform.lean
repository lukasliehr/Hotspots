import HotSpots.Sobolev.Approximation.FixedDomainUniformUpgrade

/-! Common Lipschitz control upgrades filtered `L²` convergence to uniform convergence. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

/-- The fixed-domain uniform upgrade for a bounded weight itself, without
normalizing it a second time. -/
theorem fixed_domain_weighted_uniform_upgrade_raw
    (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)]
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K)
    (hn : K.Nonempty)
    {u : ℕ → Space d → ℝ} {L : ℝ≥0}
    (hu : ∀ n, LipschitzOnWith L (u n) (closure K))
    (hi : ∀ n, MemLp (u n) 2 W.measure)
    {f : Space d → ℝ} (hf : MemLp f 2 W.measure)
    (hseq : Tendsto (fun n => (hi n).toLp (u n)) atTop (𝓝 (hf.toLp f))) :
    ∃ F : Space d → ℝ,
      LipschitzOnWith L F (closure K) ∧
      TendstoUniformlyOn u F atTop (closure K) ∧
      f =ᵐ[W.measure] F ∧
      ∀ H : Space d → ℝ, ContinuousOn H (closure K) →
        f =ᵐ[W.measure] H → EqOn F H (closure K) := by
  have transfer {g : Space d → ℝ} (hg : MemLp g 2 W.measure) :
      W.toBase ℝ (hg.toLp g) = (W.memLp_iff.mp hg).toLp g := by
    apply Lp.ext
    exact ((W.toBase_ae ℝ _).trans
      (W.base_absolutelyContinuous.ae_eq hg.coeFn_toLp)).trans
      (W.memLp_iff.mp hg).coeFn_toLp.symm
  have hbaseSeq := ((W.toBase ℝ).continuous.tendsto (hf.toLp f)).comp hseq
  simp only [Function.comp_def, transfer] at hbaseSeq
  have hiBase (n : ℕ) : MemLp (u n) 2 (volume.restrict K) := W.memLp_iff.mp (hi n)
  have hfBase : MemLp f 2 (volume.restrict K) := W.memLp_iff.mp hf
  have hCauchy : UniformCauchySeqOn u atTop (closure K) :=
    uniformCauchySeqOn_of_l2_cauchy ho hb hc hn hu hiBase hbaseSeq.cauchySeq
  obtain ⟨F, hFLip, hUniform⟩ := exists_uniform_lipschitz_limit hu hCauchy
  have hFBase : MemLp F 2 (volume.restrict K) :=
    memLp_of_continuousOn_closure ho hb hFLip.continuousOn
  have hFL2 : Tendsto (fun n => (hiBase n).toLp (u n)) atTop
      (𝓝 (hFBase.toLp F)) :=
    Sobolev.toLp_tendsto_of_uniform ho.measurableSet hiBase hFBase
      (hUniform.mono subset_closure)
  have heqLp : hfBase.toLp f = hFBase.toLp F :=
    tendsto_nhds_unique hbaseSeq hFL2
  have hrepBase : f =ᵐ[volume.restrict K] F := by
    apply hfBase.coeFn_toLp.symm.trans
    rw [heqLp]
    exact hFBase.coeFn_toLp
  have hrep : f =ᵐ[W.measure] F := W.ae_iff.mpr hrepBase
  refine ⟨F, hFLip, hUniform, hrep, ?_⟩
  intro H hH hrepH
  exact DomainBasics.continuous_representatives_agree ho hFLip.continuousOn hH
    (hrepBase.symm.trans (W.ae_iff.mp hrepH))

/-- A filter-indexed version of the fixed-domain uniform upgrade, when a
continuous representative of the `L²` limit is already supplied. -/
theorem tendstoUniformlyOn_of_eventually_lipschitz_l2
    {ι : Type*} {l : Filter ι}
    (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)]
    (ho : IsOpen K) (hc : Convex ℝ K)
    {a : Space d} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    {u : ι → Space d → ℝ} {F : Space d → ℝ} {L : ℝ≥0}
    (hu : ∀ᶠ i in l, LipschitzOnWith L (u i) (closure K))
    (hF : LipschitzOnWith L F (closure K))
    (q : ι → Lp ℝ 2 W.measure) (g : Lp ℝ 2 W.measure)
    (hrep : ∀ᶠ i in l, (q i : Space d → ℝ) =ᵐ[W.measure] u i)
    (hrepF : (g : Space d → ℝ) =ᵐ[W.measure] F)
    (hq : Tendsto q l (𝓝 g)) :
    TendstoUniformlyOn u F l (closure K) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  let rho : ℝ := min (R + r) (eps / (4 * ((L : ℝ) + 1)))
  let beta : ℝ := (W.lower : ℝ) * localVolumeConstant d r R
  let kappa : ℝ := beta * rho ^ d
  have hs : 0 < R + r := by linarith
  have hden : 0 < 4 * ((L : ℝ) + 1) := by positivity
  have hrho : 0 < rho := lt_min hs (div_pos heps hden)
  have hrhos : rho ≤ R + r := min_le_left _ _
  have hrhoe : rho ≤ eps / (4 * ((L : ℝ) + 1)) := min_le_right _ _
  have hbeta : 0 < beta := mul_pos W.lower_pos (localVolumeConstant_pos hr hrR)
  have hkappa : 0 < kappa := mul_pos hbeta (pow_pos hrho _)
  have hnorm : Tendsto (fun i => ‖q i - g‖) l (𝓝 0) := by
    have hg : Tendsto (fun _ : ι => g) l (𝓝 g) := tendsto_const_nhds
    simpa only [Function.comp_def, sub_self, norm_zero] using
      tendsto_norm.comp (hq.sub hg)
  have hsmall : ∀ᶠ i in l,
      ‖q i - g‖ < eps / 2 * Real.sqrt kappa :=
    hnorm.eventually (Iio_mem_nhds (mul_pos (half_pos heps)
      (Real.sqrt_pos.mpr hkappa)))
  filter_upwards [hu, hrep, hsmall] with i hui hrepi hsmalli
  intro x hx
  rw [Real.dist_eq]
  by_contra hnot
  have hxlarge : eps ≤ |u i x - F x| := by
    simpa only [abs_sub_comm] using (le_of_not_gt hnot)
  let h : Space d → ℝ := fun y => u i y - F y
  have hLip : LipschitzOnWith (L + L) h (closure K) := hui.sub hF
  let E : Set (Space d) := K ∩ ball x rho
  have hE : MeasurableSet E := ho.measurableSet.inter measurableSet_ball
  have hlocal : kappa ≤ W.measure.real E := by
    exact (show beta * rho ^ d ≤ W.measure.real E from
      weighted_local_volume_lower W ho hc hr hrR hinner houter hx hrho hrhos)
  have hlower (y : Space d) (hy : y ∈ E) : eps / 2 ≤ |h y| := by
    have hdxy := hLip.dist_le_mul x hx y (subset_closure hy.1)
    have hxy : dist x y < rho := by simpa only [mem_ball, dist_comm] using hy.2
    rw [Real.dist_eq] at hdxy
    have hchange : |h x - h y| ≤ eps / 2 := by
      have hmul : ((L : ℝ) + (L : ℝ)) * dist x y ≤
          ((L : ℝ) + (L : ℝ)) * rho :=
        mul_le_mul_of_nonneg_left hxy.le (by positivity)
      have hscale : ((L : ℝ) + (L : ℝ)) * rho ≤ eps / 2 := by
        have hle := mul_le_mul_of_nonneg_left hrhoe
          (show 0 ≤ (L : ℝ) + (L : ℝ) by positivity)
        calc
          ((L : ℝ) + (L : ℝ)) * rho ≤
              ((L : ℝ) + (L : ℝ)) * (eps / (4 * ((L : ℝ) + 1))) := hle
          _ ≤ eps / 2 := by
            have hratio : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
            field_simp
            nlinarith
      exact hdxy.trans (hmul.trans hscale)
    have ht : |h x| ≤ |h x - h y| + |h y| := by
      calc
        |h x| = |(h x - h y) + h y| := by ring_nf
        _ ≤ |h x - h y| + |h y| := by
          simpa only [Real.norm_eq_abs] using norm_add_le (h x - h y) (h y)
    change eps ≤ |h x| at hxlarge
    linarith
  have hdiffrep : ((q i - g : Lp ℝ 2 W.measure) : Space d → ℝ)
      =ᵐ[W.measure] h := by
    filter_upwards [Lp.coeFn_sub (q i) g, hrepi, hrepF] with y hsub hqi hgi
    rw [hsub]
    change (q i : Space d → ℝ) y - (g : Space d → ℝ) y = h y
    rw [hqi, hgi]
  have hh : MemLp h 2 W.measure := MemLp.ae_eq hdiffrep (Lp.memLp (q i - g))
  have heqLp : hh.toLp h = q i - g := Lp.ext (hh.coeFn_toLp.trans hdiffrep.symm)
  have hmass : (eps / 2) ^ 2 * W.measure.real E ≤
      ∫ y in E, ‖h y‖ ^ 2 ∂W.measure := by
    have hm := integral_mono_ae (integrable_const ((eps / 2) ^ 2))
      (hh.norm.integrable_sq.mono_measure (Measure.restrict_le_self))
      ((ae_restrict_mem hE).mono fun y hy => by
        have hy' := hlower y hy
        change (eps / 2) ^ 2 ≤ ‖h y‖ ^ 2
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (h y)])
    simpa only [integral_const, smul_eq_mul,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, mul_comm] using hm
  have hwhole : (∫ y in E, ‖h y‖ ^ 2 ∂W.measure) ≤
      ∫ y, ‖h y‖ ^ 2 ∂W.measure :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) hh.norm.integrable_sq
  have hlowerNorm : (eps / 2) ^ 2 * kappa ≤ ‖q i - g‖ ^ 2 := by
    calc
      (eps / 2) ^ 2 * kappa ≤ (eps / 2) ^ 2 * W.measure.real E :=
        mul_le_mul_of_nonneg_left hlocal (sq_nonneg (eps / 2))
      _ ≤ ∫ y in E, ‖h y‖ ^ 2 ∂W.measure := hmass
      _ ≤ ∫ y, ‖h y‖ ^ 2 ∂W.measure := hwhole
      _ = ‖hh.toLp h‖ ^ 2 := by simpa only using (Sobolev.norm_toLp_sq hh).symm
      _ = ‖q i - g‖ ^ 2 := by rw [heqLp]
  have hupperNorm : ‖q i - g‖ ^ 2 < (eps / 2) ^ 2 * kappa := by
    have hsqrt : 0 ≤ Real.sqrt kappa := Real.sqrt_nonneg _
    have hsqrtSq : Real.sqrt kappa ^ 2 = kappa := Real.sq_sqrt hkappa.le
    have hsquare := (sq_lt_sq₀ (norm_nonneg (q i - g))
      (mul_nonneg (half_pos heps).le hsqrt)).2 hsmalli
    rw [mul_pow, hsqrtSq] at hsquare
    exact hsquare
  exact (not_lt_of_ge hlowerNorm) hupperNorm

end HotSpots.ConvexDomain
