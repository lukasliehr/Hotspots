import HotSpots.Sobolev.Approximation.FixedDomainUniformUpgrade

/-! A fixed core controls a relatively Lipschitz maximum on a larger domain. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K D : Set (Space d)}

/-- If the maximum on a larger domain is at most twice the maximum on a
fixed convex core, a Lipschitz bound proportional to the larger maximum and
a fixed-core `L²` bound give a uniform quadratic bound for that maximum. -/
theorem relative_max_square_bound
    (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)]
    (ho : IsOpen K) (hc : Convex ℝ K)
    {a : Space d} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hKD : closure K ⊆ closure D)
    {f : Space d → ℝ} {M Mc Q CL : ℝ}
    (hM : 0 ≤ M) (hMc : 0 ≤ Mc) (hQ : 0 ≤ Q) (hCL : 0 ≤ CL)
    (habsorb : M ≤ 2 * Mc)
    (hmax : ∃ x ∈ closure K, |f x| = Mc)
    (hLip : LipschitzOnWith ⟨CL * M, mul_nonneg hCL hM⟩ f (closure D))
    (hi : MemLp f 2 W.measure)
    (hnorm : ‖hi.toLp f‖ ≤ Q) :
    let ρ := min (R + r) (1 / (4 * (CL + 1)))
    M ^ 2 * ((W.lower : ℝ) * localVolumeConstant d r R * ρ ^ d) ≤ 16 * Q ^ 2 := by
  let ρ : ℝ := min (R + r) (1 / (4 * (CL + 1)))
  have hs : 0 < R + r := by linarith
  have hden : 0 < 4 * (CL + 1) := by positivity
  have hρ : 0 < ρ := lt_min hs (one_div_pos.mpr hden)
  have hρs : ρ ≤ R + r := min_le_left _ _
  have hρc : ρ ≤ 1 / (4 * (CL + 1)) := min_le_right _ _
  let beta : ℝ := (W.lower : ℝ) * localVolumeConstant d r R
  have hbeta : 0 < beta := mul_pos W.lower_pos (localVolumeConstant_pos hr hrR)
  obtain ⟨x, hx, hxeq⟩ := hmax
  let E : Set (Space d) := K ∩ ball x ρ
  have hE : MeasurableSet E := ho.measurableSet.inter measurableSet_ball
  have hlocal : beta * ρ ^ d ≤ W.measure.real E := by
    exact weighted_local_volume_lower W ho hc hr hrR hinner houter
      hx hρ hρs
  have hdist (y : Space d) (hy : y ∈ E) : |f x - f y| ≤ Mc / 2 := by
    have hd := hLip.dist_le_mul x (hKD hx) y (hKD (subset_closure hy.1))
    have hxy : dist x y < ρ := by simpa only [mem_ball, dist_comm] using hy.2
    rw [Real.dist_eq] at hd
    have hstep : CL * M * dist x y ≤ CL * M * ρ :=
      mul_le_mul_of_nonneg_left hxy.le (mul_nonneg hCL hM)
    have hcoef : CL * M * ρ ≤ Mc / 2 := by
      have hc1 : CL ≤ CL + 1 := by linarith
      have hcp : 0 < CL + 1 := by linarith
      have hrho : ρ ≤ (4 * (CL + 1))⁻¹ := by simpa only [one_div] using hρc
      have hprod := mul_le_mul_of_nonneg_left habsorb hCL
      have hscale := mul_le_mul_of_nonneg_right hprod hρ.le
      have hratio : CL / (CL + 1) ≤ 1 := (div_le_one hcp).2 hc1
      calc
        CL * M * ρ ≤ CL * (2 * Mc) * ρ := by nlinarith
        _ ≤ CL * (2 * Mc) * (4 * (CL + 1))⁻¹ := by
          exact mul_le_mul_of_nonneg_left hrho (mul_nonneg hCL (mul_nonneg (by norm_num) hMc))
        _ = Mc / 2 * (CL / (CL + 1)) := by field_simp; ring
        _ ≤ Mc / 2 := by
          exact mul_le_of_le_one_right (by positivity) hratio
    exact hd.trans (hstep.trans hcoef)
  have hlower (y : Space d) (hy : y ∈ E) : Mc / 2 ≤ |f y| := by
    have ht : |f x| ≤ |f x - f y| + |f y| := by
      calc
        |f x| = |(f x - f y) + f y| := by ring_nf
        _ ≤ |f x - f y| + |f y| := by
          simpa only [Real.norm_eq_abs] using norm_add_le (f x - f y) (f y)
    rw [hxeq] at ht
    linarith [hdist y hy]
  have hmass : (Mc / 2) ^ 2 * W.measure.real E ≤
      ∫ y in E, ‖f y‖ ^ 2 ∂W.measure := by
    have hm := integral_mono_ae (integrable_const ((Mc / 2) ^ 2))
      (hi.norm.integrable_sq.mono_measure (Measure.restrict_le_self))
      ((ae_restrict_mem hE).mono fun y hy => by
        have hy' := hlower y hy
        change (Mc / 2) ^ 2 ≤ ‖f y‖ ^ 2
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (f y)])
    simpa only [integral_const, smul_eq_mul,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, mul_comm] using hm
  have hwhole : (∫ y in E, ‖f y‖ ^ 2 ∂W.measure) ≤
      ∫ y, ‖f y‖ ^ 2 ∂W.measure :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) hi.norm.integrable_sq
  have henergy : (Mc / 2) ^ 2 * (beta * ρ ^ d) ≤ Q ^ 2 := by
    calc
      (Mc / 2) ^ 2 * (beta * ρ ^ d) ≤
          (Mc / 2) ^ 2 * W.measure.real E :=
        mul_le_mul_of_nonneg_left hlocal (sq_nonneg (Mc / 2))
      _ ≤ ∫ y in E, ‖f y‖ ^ 2 ∂W.measure := hmass
      _ ≤ ∫ y, ‖f y‖ ^ 2 ∂W.measure := hwhole
      _ = ‖hi.toLp f‖ ^ 2 := by
        simpa only using (Sobolev.norm_toLp_sq hi).symm
      _ ≤ Q ^ 2 := (sq_le_sq₀ (norm_nonneg _) hQ).2 hnorm
  have hM2 : M ^ 2 ≤ 4 * Mc ^ 2 := by nlinarith [sq_nonneg (M - 2 * Mc)]
  have hk : 0 ≤ beta * ρ ^ d := mul_nonneg hbeta.le (pow_nonneg hρ.le _)
  calc
    M ^ 2 * (beta * ρ ^ d) ≤ (4 * Mc ^ 2) * (beta * ρ ^ d) :=
      mul_le_mul_of_nonneg_right hM2 hk
    _ = 16 * ((Mc / 2) ^ 2 * (beta * ρ ^ d)) := by ring
    _ ≤ 16 * Q ^ 2 := mul_le_mul_of_nonneg_left henergy (by norm_num)

end HotSpots.ConvexDomain
