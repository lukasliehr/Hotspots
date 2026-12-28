import HotSpots.Sobolev.Approximation.ConvexUniformCauchy
import HotSpots.Ratio.Basic
import HotSpots.Wings.Confinement.SlabAffine
import HotSpots.Sobolev.Cylinder.SobolevNormFormula
import HotSpots.Sobolev.Approximation.UniformL2Limit
import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Quantitative and sequential fixed-domain upgrades from weighted L² control. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

private theorem power_bound_to_rpow {H A Q : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hpow : H ^ (d + 2) ≤ A * Q ^ 2) :
    H ≤ A ^ (1 / ((d + 2 : ℕ) : ℝ)) * Q ^ (2 / ((d + 2 : ℕ) : ℝ)) := by
  let z : ℝ := ((d + 2 : ℕ) : ℝ)
  have hz : 0 < z := by positivity
  have hpow' : H ^ z ≤ A * Q ^ 2 := by
    simpa only [z, Real.rpow_natCast] using hpow
  have hroot : H ≤ (A * Q ^ 2) ^ z⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos hH (mul_nonneg hA (sq_nonneg Q)) hz).2 hpow'
  calc
    H ≤ (A * Q ^ 2) ^ z⁻¹ := hroot
    _ = A ^ z⁻¹ * (Q ^ 2) ^ z⁻¹ := by rw [Real.mul_rpow hA (sq_nonneg Q)]
    _ = A ^ (1 / ((d + 2 : ℕ) : ℝ)) *
        Q ^ (2 / ((d + 2 : ℕ) : ℝ)) := by
      rw [show z⁻¹ = 1 / ((d + 2 : ℕ) : ℝ) by simp [z],
        ← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ]
      congr 2
      simp [div_eq_mul_inv]

private theorem first_regime_factor_eq {β s : ℝ} (d : ℕ)
    (hβ : 0 < β) (hs : 0 < s) :
    (4 / (β * s ^ d)) ^ (1 / (2 : ℝ)) =
      2 * β ^ (-(1 : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
  have hβ0 : 0 ≤ β := hβ.le
  have hs0 : 0 ≤ s := hs.le
  rw [Real.div_rpow (by norm_num) (mul_nonneg hβ0 (pow_nonneg hs0 _))]
  have hfour : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [hfour, Real.mul_rpow hβ0 (pow_nonneg hs0 _), div_eq_mul_inv,
    mul_inv_rev]
  have hβinv : (β ^ (1 / (2 : ℝ)))⁻¹ = β ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg hβ0]
    congr 1
    ring
  have hsinv : ((s ^ d : ℝ) ^ (1 / (2 : ℝ)))⁻¹ =
      s ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs0, ← Real.rpow_neg hs0]
    congr 1
    ring
  rw [hβinv, hsinv]
  ring

/-- The local-volume argument, stated with its two exact power regimes. -/
theorem fixed_domain_pointwise_bound_of_local_volume
    {ν : Measure (Space d)} [IsFiniteMeasure ν]
    {β s L : ℝ} (hβ : 0 < β) (hs : 0 < s) (hL : 0 ≤ L)
    (hK : MeasurableSet K)
    (hlocal : ∀ x ∈ closure K, ∀ ρ, 0 < ρ → ρ ≤ s →
      β * ρ ^ d ≤ ν.real (K ∩ ball x ρ))
    {h : Space d → ℝ} (hh : LipschitzOnWith ⟨L, hL⟩ h (closure K))
    (hi : MemLp h 2 ν) (x : Space d) (hx : x ∈ closure K) :
    |h x| ≤ max
      (2 * β ^ (-(1 : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * ‖hi.toLp h‖)
      (((2 : ℝ) ^ (d + 2) * (L + 1) ^ d / β) ^
          (1 / ((d + 2 : ℕ) : ℝ)) *
        ‖hi.toLp h‖ ^ (2 / ((d + 2 : ℕ) : ℝ))) := by
  let H : ℝ := |h x|
  let Q : ℝ := ‖hi.toLp h‖
  have hH : 0 ≤ H := abs_nonneg _
  have hQ : 0 ≤ Q := norm_nonneg _
  change H ≤ max
    (2 * β ^ (-(1 : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * Q)
    (((2 : ℝ) ^ (d + 2) * (L + 1) ^ d / β) ^
        (1 / ((d + 2 : ℕ) : ℝ)) * Q ^ (2 / ((d + 2 : ℕ) : ℝ)))
  by_cases hHzero : H = 0
  · rw [hHzero]
    exact le_max_of_le_left <| mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hβ.le _))
        (Real.rpow_nonneg hs.le _)) hQ
  have hHpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hHzero)
  let ρ : ℝ := min s (H / (2 * (L + 1)))
  have hden : 0 < 2 * (L + 1) := by positivity
  have hρpos : 0 < ρ := lt_min hs (div_pos hHpos hden)
  have hρs : ρ ≤ s := min_le_left _ _
  have hρH : ρ ≤ H / (2 * (L + 1)) := min_le_right _ _
  let E : Set (Space d) := K ∩ ball x ρ
  have hE : MeasurableSet E := by
    exact hK.inter measurableSet_ball
  have hrad : L * ρ ≤ H / 2 := by
    have := (le_div_iff₀ hden).mp hρH
    nlinarith
  have hlower (y : Space d) (hy : y ∈ E) : H / 2 ≤ |h y| := by
    have hd := hh.dist_le_mul x hx y (subset_closure hy.1)
    have hdist : dist x y < ρ := by simpa only [mem_ball, dist_comm] using hy.2
    rw [Real.dist_eq] at hd
    have hdiff : |h x - h y| ≤ H / 2 := by
      exact hd.trans ((mul_le_mul_of_nonneg_left hdist.le hL).trans hrad)
    have ht : |h x| ≤ |h x - h y| + |h y| := by
      calc
        |h x| = |(h x - h y) + h y| := by ring_nf
        _ ≤ |h x - h y| + |h y| := by
          simpa only [Real.norm_eq_abs] using norm_add_le (h x - h y) (h y)
    dsimp only [H] at hHpos ⊢
    linarith
  have hmass : (H / 2) ^ 2 * ν.real E ≤ ∫ y in E, ‖h y‖ ^ 2 ∂ν := by
    have hm := integral_mono_ae (integrable_const ((H / 2) ^ 2))
      (hi.norm.integrable_sq.mono_measure (Measure.restrict_le_self))
      ((ae_restrict_mem hE).mono fun y hy => by
        have hy' := hlower y hy
        change (H / 2) ^ 2 ≤ ‖h y‖ ^ 2
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (h y)])
    simpa only [integral_const, smul_eq_mul,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, mul_comm] using hm
  have hwhole : (∫ y in E, ‖h y‖ ^ 2 ∂ν) ≤ ∫ y, ‖h y‖ ^ 2 ∂ν :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) hi.norm.integrable_sq
  have henergy : (H / 2) ^ 2 * (β * ρ ^ d) ≤ Q ^ 2 := by
    have hvol := mul_le_mul_of_nonneg_left
      (hlocal x hx ρ hρpos hρs) (sq_nonneg (H / 2))
    calc
      (H / 2) ^ 2 * (β * ρ ^ d) ≤ (H / 2) ^ 2 * ν.real E := hvol
      _ ≤ ∫ y in E, ‖h y‖ ^ 2 ∂ν := hmass
      _ ≤ ∫ y, ‖h y‖ ^ 2 ∂ν := hwhole
      _ = Q ^ 2 := by
        simpa only [Q] using (Sobolev.norm_toLp_sq hi).symm
  rcases min_cases s (H / (2 * (L + 1))) with hρ | hρ
  · have hfirstPow : H ^ 2 ≤ (4 / (β * s ^ d)) * Q ^ 2 := by
      have hρeq : ρ = s := by simpa only [ρ] using hρ.1
      rw [hρeq] at henergy
      have hpos : 0 < β * s ^ d := mul_pos hβ (pow_pos hs _)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpos).2
      nlinarith
    have hAfirst : 0 ≤ 4 / (β * s ^ d) := by positivity
    have hfirst := power_bound_to_rpow (d := 0) hH hAfirst hQ
      (by simpa using hfirstPow)
    have he1 : 1 / (((0 + 2 : ℕ) : ℝ)) = 1 / (2 : ℝ) := by norm_num
    have he2 : 2 / (((0 + 2 : ℕ) : ℝ)) = (1 : ℝ) := by norm_num
    rw [he1, he2, Real.rpow_one] at hfirst
    apply le_max_of_le_left
    rw [← first_regime_factor_eq d hβ hs]
    exact hfirst
  · have hsecondPow : H ^ (d + 2) ≤
        ((2 : ℝ) ^ (d + 2) * (L + 1) ^ d / β) * Q ^ 2 := by
      have hρeq : ρ = H / (2 * (L + 1)) := by simpa only [ρ] using hρ.1
      rw [hρeq] at henergy
      have hLp : 0 < L + 1 := by positivity
      have hdenpow : 0 < (2 * (L + 1)) ^ d := pow_pos (by positivity) _
      have hdrewrite : (H / (2 * (L + 1))) ^ d =
          H ^ d / (2 * (L + 1)) ^ d := by rw [div_pow]
      rw [hdrewrite] at henergy
      have hscale := mul_le_mul_of_nonneg_left henergy
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hdenpow.le)
      have hsimpl : H ^ (d + 2) * β ≤
          ((2 : ℝ) ^ (d + 2) * (L + 1) ^ d) * Q ^ 2 := by
        calc
          H ^ (d + 2) * β =
              (4 * (2 * (L + 1)) ^ d) *
                ((H / 2) ^ 2 * (β * (H ^ d / (2 * (L + 1)) ^ d))) := by
                  rw [pow_add, pow_two, mul_pow]
                  field_simp
                  ring
          _ ≤ (4 * (2 * (L + 1)) ^ d) * Q ^ 2 := hscale
          _ = ((2 : ℝ) ^ (d + 2) * (L + 1) ^ d) * Q ^ 2 := by
            have htwo : (2 : ℝ) ^ (d + 2) = 4 * (2 : ℝ) ^ d := by
              rw [pow_add]
              norm_num
              ring
            have hmul : (2 * (L + 1)) ^ d =
                (2 : ℝ) ^ d * (L + 1) ^ d := mul_pow _ _ _
            rw [hmul, htwo]
            ring
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hβ).2 hsimpl
    have hA : 0 ≤ (2 : ℝ) ^ (d + 2) * (L + 1) ^ d / β := by positivity
    have hsecond := power_bound_to_rpow hH hA hQ hsecondPow
    exact le_max_of_le_right hsecond

/-- The normalized weighted local-volume coefficient. -/
def fixedDomainBeta (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (r R : ℝ) : ℝ :=
  (W.lower : ℝ) * localVolumeConstant d r R / W.measure.real univ

theorem fixedDomainBeta_pos (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (hK0 : volume.restrict K ≠ 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    0 < fixedDomainBeta W r R := by
  have hmass : 0 < W.measure.real univ :=
    ENNReal.toReal_pos (W.mass_ne_zero hK0) W.mass_lt_top.ne
  exact div_pos (mul_pos W.lower_pos (localVolumeConstant_pos hr hrR)) hmass

/-- The exact quantitative estimate for the fixed normalized weighted domain. -/
theorem fixed_domain_weighted_pointwise_bound
    (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (hK0 : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hc : Convex ℝ K)
    {a : Space d} {r R L : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hL : 0 ≤ L)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    {h : Space d → ℝ}
    (hh : LipschitzOnWith ⟨L, hL⟩ h (closure K))
    (hi : MemLp h 2 (W.normalize hK0).measure)
    (x : Space d) (hx : x ∈ closure K) :
    |h x| ≤ max
      (2 * (fixedDomainBeta W r R) ^ (-(1 : ℝ) / 2) *
        (R + r) ^ (-(d : ℝ) / 2) * ‖hi.toLp h‖)
      (((2 : ℝ) ^ (d + 2) * (L + 1) ^ d / fixedDomainBeta W r R) ^
          (1 / ((d + 2 : ℕ) : ℝ)) *
        ‖hi.toLp h‖ ^ (2 / ((d + 2 : ℕ) : ℝ))) := by
  have hs : 0 < R + r := by linarith
  have hlocal : ∀ z ∈ closure K, ∀ ρ, 0 < ρ → ρ ≤ R + r →
      fixedDomainBeta W r R * ρ ^ d ≤
        (W.normalize hK0).measure.real (K ∩ ball z ρ) := by
    intro z hz ρ hρ hρs
    exact normalized_local_volume_lower W hK0 ho hc hr hrR hinner houter hz hρ hρs
  exact fixed_domain_pointwise_bound_of_local_volume
    (ν := (W.normalize hK0).measure)
    (fixedDomainBeta_pos W hK0 hr hrR) hs hL ho.measurableSet
    hlocal hh hi x hx

/-- Compact attainment turns the pointwise estimate into the displayed maximum bound. -/
theorem exists_max_fixed_domain_weighted_bound
    (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (hK0 : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K)
    (hn : K.Nonempty)
    {a : Space d} {r R L : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hL : 0 ≤ L)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    {h : Space d → ℝ}
    (hh : LipschitzOnWith ⟨L, hL⟩ h (closure K))
    (hi : MemLp h 2 (W.normalize hK0).measure) :
    ∃ x ∈ closure K,
      (∀ y ∈ closure K, |h y| ≤ |h x|) ∧
      |h x| ≤ max
        (2 * (fixedDomainBeta W r R) ^ (-(1 : ℝ) / 2) *
          (R + r) ^ (-(d : ℝ) / 2) * ‖hi.toLp h‖)
        (((2 : ℝ) ^ (d + 2) * (L + 1) ^ d / fixedDomainBeta W r R) ^
            (1 / ((d + 2 : ℕ) : ℝ)) *
          ‖hi.toLp h‖ ^ (2 / ((d + 2 : ℕ) : ℝ))) := by
  obtain ⟨x, hx, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hn.closure
    hh.continuousOn.abs
  exact ⟨x, hx, (isMaxOn_iff.mp hmax),
    fixed_domain_weighted_pointwise_bound W hK0 ho hc hr hrR hL
      hinner houter hh hi x hx⟩

/-- A common Lipschitz bound and convergence in the fixed normalized weighted L²
space upgrade to uniform convergence to the unique continuous representative. -/
theorem fixed_domain_weighted_uniform_upgrade
    (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (hK0 : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K)
    (hn : K.Nonempty)
    {u : ℕ → Space d → ℝ} {L : ℝ≥0}
    (hu : ∀ n, LipschitzOnWith L (u n) (closure K))
    (hi : ∀ n, MemLp (u n) 2 (W.normalize hK0).measure)
    {f : Space d → ℝ} (hf : MemLp f 2 (W.normalize hK0).measure)
    (hseq : Tendsto (fun n => (hi n).toLp (u n)) atTop (𝓝 (hf.toLp f))) :
    ∃ F : Space d → ℝ,
      LipschitzOnWith L F (closure K) ∧
      TendstoUniformlyOn u F atTop (closure K) ∧
      f =ᵐ[(W.normalize hK0).measure] F ∧
      ∀ H : Space d → ℝ, ContinuousOn H (closure K) →
        f =ᵐ[(W.normalize hK0).measure] H → EqOn F H (closure K) := by
  let V := W.normalize hK0
  have transfer {g : Space d → ℝ} (hg : MemLp g 2 V.measure) :
      V.toBase ℝ (hg.toLp g) = (V.memLp_iff.mp hg).toLp g := by
    apply Lp.ext
    exact ((V.toBase_ae ℝ _).trans
      (V.base_absolutelyContinuous.ae_eq hg.coeFn_toLp)).trans
      (V.memLp_iff.mp hg).coeFn_toLp.symm
  have hbaseSeq := ((V.toBase ℝ).continuous.tendsto (hf.toLp f)).comp hseq
  simp only [Function.comp_def, transfer] at hbaseSeq
  have hiBase (n : ℕ) : MemLp (u n) 2 (volume.restrict K) := V.memLp_iff.mp (hi n)
  have hfBase : MemLp f 2 (volume.restrict K) := V.memLp_iff.mp hf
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
  have hrep : f =ᵐ[V.measure] F := V.ae_iff.mpr hrepBase
  refine ⟨F, hFLip, hUniform, hrep, ?_⟩
  intro H hH hrepH
  exact DomainBasics.continuous_representatives_agree ho hFLip.continuousOn hH
    (hrepBase.symm.trans (V.ae_iff.mp hrepH))

end HotSpots.ConvexDomain
