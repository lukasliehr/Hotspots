import HotSpots.Sobolev.Approximation.ConvexUniformCauchy
import HotSpots.Sobolev.Approximation.UniformL2Limit
import HotSpots.Wings.Confinement.SlabAffine
import HotSpots.Ratio.Basic

/-! A compactness contradiction used for normalized barrel traces.  A
sequence with a common Lipschitz constant cannot have supremum norm one on a
fixed bounded convex base while converging to zero in `L²`. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.ConvexDomain

variable {d : ℕ} {D : Set (Space d)}

theorem no_unit_sup_lipschitz_l2_zero
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    {q : ℕ → Space d → ℝ} {L : ℝ≥0}
    (hLip : ∀ n, LipschitzOnWith L (q n) (closure D))
    (hMem : ∀ n, MemLp (q n) 2 (volume.restrict D))
    (hL2 : Tendsto (fun n => (hMem n).toLp (q n)) atTop (𝓝 0))
    (hunit : ∀ n, ∃ x ∈ closure D, ‖q n x‖ = 1) : False := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hCauchy : CauchySeq (fun n => (hMem n).toLp (q n)) := hL2.cauchySeq
  have hUniformCauchy : UniformCauchySeqOn q atTop (closure D) :=
    uniformCauchySeqOn_of_l2_cauchy ho hb hc hn hLip hMem hCauchy
  obtain ⟨F, hFLip, hUniform⟩ := exists_uniform_lipschitz_limit hLip hUniformCauchy
  have hFMem : MemLp F 2 (volume.restrict D) :=
    memLp_of_continuousOn_closure ho hb hFLip.continuousOn
  have hFL2 : Tendsto (fun n => (hMem n).toLp (q n)) atTop (𝓝 (hFMem.toLp F)) :=
    Sobolev.toLp_tendsto_of_uniform ho.measurableSet hMem hFMem
      (hUniform.mono subset_closure)
  have hFzeroLp : hFMem.toLp F = 0 := tendsto_nhds_unique hFL2 hL2
  have hFae : F =ᵐ[volume.restrict D] (fun _ => (0 : ℝ)) := by
    have hz : (0 : Lp ℝ 2 (volume.restrict D)) =ᵐ[volume.restrict D]
        (fun _ => (0 : ℝ)) := Lp.coeFn_zero ℝ 2 (volume.restrict D)
    exact hFMem.coeFn_toLp.symm.trans (hFzeroLp ▸ hz)
  have hFzero : EqOn F (fun _ => (0 : ℝ)) (closure D) :=
    DomainBasics.continuous_representatives_agree ho hFLip.continuousOn continuousOn_const
      hFae
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hUniform (1 / 2 : ℝ) (by norm_num))
  obtain ⟨x, hx, hqx⟩ := hunit N
  have hdist := hN N (le_refl N) x hx
  rw [hFzero hx, Real.dist_eq] at hdist
  have : ‖q N x‖ < 1 / 2 := by
    simpa only [Pi.zero_apply, zero_sub, abs_neg, Real.norm_eq_abs] using hdist
  rw [hqx] at this
  norm_num at this

/-- Normalize a trace by its attained supremum. -/
def normalizedTrace (q : ℕ → Space d → ℝ) (Q : ℕ → ℝ) (n : ℕ) : Space d → ℝ :=
  fun x => (Q n)⁻¹ * q n x

theorem normalizedTrace_memLp {q : ℕ → Space d → ℝ} {Q : ℕ → ℝ}
    (hMem : ∀ n, MemLp (q n) 2 (volume.restrict D)) (n : ℕ) :
    MemLp (normalizedTrace q Q n) 2 (volume.restrict D) :=
  (hMem n).const_smul (Q n)⁻¹

/-- The exact compactness step in the barrel trace argument.  If every
subsequence along which the attained trace supremum diverges has normalized
`L²` limit zero, relative Lipschitz control rules out such a subsequence and
therefore bounds all trace suprema. -/
theorem trace_sup_bounded_of_normalized_l2_vanishes
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (q : ℕ → Space d → ℝ) (Q : ℕ → ℝ) (L : ℝ≥0)
    (hQ : ∀ n, 0 ≤ Q n)
    (hattain : ∀ n, ∃ x ∈ closure D, ‖q n x‖ = Q n)
    (hLip : ∀ n, LipschitzOnWith (L * ⟨Q n, hQ n⟩) (q n) (closure D))
    (hMem : ∀ n, MemLp (q n) 2 (volume.restrict D))
    (hvanish : ∀ e : ℕ → ℕ, Tendsto e atTop atTop →
      Tendsto (Q ∘ e) atTop atTop →
      Tendsto (fun n => (normalizedTrace_memLp (D := D) hMem (e n)).toLp
        (normalizedTrace q Q (e n))) atTop (𝓝 0)) :
    BddAbove (range Q) := by
  by_contra hunbounded
  have hexists (n : ℕ) : ∃ j : ℕ,
      (n : ℝ) + (∑ i ∈ Finset.range n, |Q i|) + 1 < Q j := by
    obtain ⟨a, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp hunbounded
      ((n : ℝ) + (∑ i ∈ Finset.range n, |Q i|) + 1)
    exact ⟨j, hj⟩
  choose e he using hexists
  have he_index (n : ℕ) : n ≤ e n := by
    by_contra hnot
    have hjn : e n < n := Nat.lt_of_not_ge hnot
    have hsingle : |Q (e n)| ≤ ∑ i ∈ Finset.range n, |Q i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (Q i)) (Finset.mem_range.mpr hjn)
    have hQsum : Q (e n) ≤ ∑ i ∈ Finset.range n, |Q i| :=
      (le_abs_self (Q (e n))).trans hsingle
    have hsumlt : (∑ i ∈ Finset.range n, |Q i|) <
        (n : ℝ) + (∑ i ∈ Finset.range n, |Q i|) + 1 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact (not_lt_of_ge (hQsum.trans hsumlt.le)) (he n)
  have he_tendsto : Tendsto e atTop atTop :=
    tendsto_atTop_mono he_index tendsto_id
  have hQe_tendsto : Tendsto (Q ∘ e) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hnN
    have hmain : (n : ℝ) < Q (e n) := by
      have hsum : 0 ≤ ∑ i ∈ Finset.range n, |Q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith [he n]
    exact (lt_trans (lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)) hmain).le
  have hQe_pos (n : ℕ) : 0 < Q (e n) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, |Q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [he n]
  have hnormLip (n : ℕ) :
      LipschitzOnWith L (normalizedTrace q Q (e n)) (closure D) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hraw := (hLip (e n)).dist_le_mul x hx y hy
    change |q (e n) x - q (e n) y| ≤
      ((L : ℝ) * Q (e n)) * dist x y at hraw
    dsimp only [normalizedTrace]
    rw [Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hQ (e n)))]
    calc
      (Q (e n))⁻¹ * |q (e n) x - q (e n) y| ≤
          (Q (e n))⁻¹ * (((L : ℝ) * Q (e n)) * dist x y) := by
            exact mul_le_mul_of_nonneg_left hraw
              (inv_nonneg.mpr (hQ (e n)))
      _ = ((Q (e n))⁻¹ * Q (e n)) * ((L : ℝ) * dist x y) := by ring
      _ = (L : ℝ) * dist x y := by rw [inv_mul_cancel₀ (hQe_pos n).ne', one_mul]
  have hnormUnit (n : ℕ) : ∃ x ∈ closure D,
      ‖normalizedTrace q Q (e n) x‖ = 1 := by
    obtain ⟨x, hx, hqx⟩ := hattain (e n)
    refine ⟨x, hx, ?_⟩
    dsimp only [normalizedTrace]
    rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (hQe_pos n), hqx,
      inv_mul_cancel₀ (hQe_pos n).ne']
  exact no_unit_sup_lipschitz_l2_zero ho hb hc hn hnormLip
    (fun n => normalizedTrace_memLp (D := D) hMem (e n))
    (hvanish e he_tendsto hQe_tendsto) hnormUnit

/-- A form of the normalized compactness contradiction whose vanishing
hypothesis is discharged by a uniformly small trace-average error and an
L²-bounded family of averages. -/
theorem trace_sup_bounded_of_average_l2
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (q a : ℕ → Space d → ℝ) (Q : ℕ → ℝ) (L : ℝ≥0) (eps : ℕ → ℝ)
    (hQ : ∀ n, 0 < Q n)
    (hattain : ∀ n, ∃ x ∈ closure D, ‖q n x‖ = Q n)
    (hLip : ∀ n, LipschitzOnWith (L * ⟨Q n, (hQ n).le⟩) (q n) (closure D))
    (hqMem : ∀ n, MemLp (q n) 2 (volume.restrict D))
    (haMem : ∀ n, MemLp (a n) 2 (volume.restrict D))
    (haBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖(haMem n).toLp (a n)‖ ≤ M)
    (heps : ∀ n, 0 ≤ eps n) (heps0 : Tendsto eps atTop (𝓝 0))
    (herror : ∀ n, ∀ x ∈ D, |q n x - a n x| ≤ eps n * Q n) :
    BddAbove (range Q) := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM, haM⟩ := haBound
  apply trace_sup_bounded_of_normalized_l2_vanishes ho hb hc hn q Q L
    (fun n => (hQ n).le) hattain hLip hqMem
  intro e he hQe
  let z (n : ℕ) : Lp ℝ 2 (volume.restrict D) :=
    (normalizedTrace_memLp (D := D) hqMem (e n)).toLp
      (normalizedTrace q Q (e n))
  let av (n : ℕ) : Lp ℝ 2 (volume.restrict D) :=
    (haMem (e n)).toLp (a (e n))
  have hQinv : Tendsto (fun n => (Q (e n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hQe
  have hright : Tendsto (fun n =>
      (((measureUnivNNReal (volume.restrict D) ^
        (2 : ENNReal).toReal⁻¹ : ℝ≥0) : ℝ) * eps (e n)) +
        (Q (e n))⁻¹ * M) atTop (𝓝 0) := by
    have heps' := heps0.comp he
    simpa only [Function.comp_apply, zero_add, add_zero, zero_mul, mul_zero,
      mul_comm] using
      ((heps'.const_mul
      (((measureUnivNNReal (volume.restrict D) ^
        (2 : ENNReal).toReal⁻¹ : ℝ≥0) : ℝ))).add (hQinv.mul_const M))
  have hnorm (n : ℕ) : ‖z n‖ ≤
      (((measureUnivNNReal (volume.restrict D) ^
        (2 : ENNReal).toReal⁻¹ : ℝ≥0) : ℝ) * eps (e n)) +
        (Q (e n))⁻¹ * M := by
    have hdiff : ‖z n - (Q (e n))⁻¹ • av n‖ ≤
        ((measureUnivNNReal (volume.restrict D) ^
          (2 : ENNReal).toReal⁻¹ : ℝ≥0) : ℝ) * eps (e n) := by
      apply Lp.norm_le_of_ae_bound (heps (e n))
      filter_upwards [
        (normalizedTrace_memLp (D := D) hqMem (e n)).coeFn_toLp,
        (haMem (e n)).coeFn_toLp,
        Lp.coeFn_sub (z n) ((Q (e n))⁻¹ • av n),
        Lp.coeFn_smul (Q (e n))⁻¹ (av n),
        ae_restrict_mem ho.measurableSet] with x hz ha hsub hsm hx
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hz, ha]
      dsimp only [normalizedTrace]
      rw [← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (hQ (e n)).le)]
      calc
        (Q (e n))⁻¹ * |q (e n) x - a (e n) x| ≤
            (Q (e n))⁻¹ * (eps (e n) * Q (e n)) :=
          mul_le_mul_of_nonneg_left (herror (e n) x hx)
            (inv_nonneg.mpr (hQ (e n)).le)
        _ = eps (e n) * ((Q (e n))⁻¹ * Q (e n)) := by ring
        _ = eps (e n) := by
          rw [inv_mul_cancel₀ (hQ (e n)).ne', mul_one]
    calc
      ‖z n‖ ≤ ‖z n - (Q (e n))⁻¹ • av n‖ +
          ‖(Q (e n))⁻¹ • av n‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (z n - (Q (e n))⁻¹ • av n) ((Q (e n))⁻¹ • av n)
      _ ≤ (((measureUnivNNReal (volume.restrict D) ^
          (2 : ENNReal).toReal⁻¹ : ℝ≥0) : ℝ) * eps (e n)) +
          (Q (e n))⁻¹ * M := by
        apply add_le_add hdiff
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hQ (e n)))]
        exact mul_le_mul_of_nonneg_left (haM (e n))
          (inv_nonneg.mpr (hQ (e n)).le)
  have hz0 : Tendsto z atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (z n))
      (Eventually.of_forall hnorm) hright
  exact hz0

/-- Once the relative trace suprema are bounded, their `L²` convergence and
relative Lipschitz estimate upgrade to uniform convergence on the closed
convex base. -/
theorem relative_lipschitz_l2_tendsto_uniformly
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (q : ℕ → Space d → ℝ) (Q : ℕ → ℝ) (L : ℝ≥0)
    (hQ : ∀ n, 0 ≤ Q n) (hQbounded : BddAbove (range Q))
    (hLip : ∀ n, LipschitzOnWith (L * ⟨Q n, hQ n⟩) (q n) (closure D))
    (hMem : ∀ n, MemLp (q n) 2 (volume.restrict D))
    (phi : Space d → ℝ) (hphi : ContinuousOn phi (closure D))
    (hphiMem : MemLp phi 2 (volume.restrict D))
    (hL2 : Tendsto (fun n => (hMem n).toLp (q n)) atTop (𝓝 (hphiMem.toLp phi))) :
    TendstoUniformlyOn q phi atTop (closure D) := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM⟩ := hQbounded
  have hM0 : 0 ≤ M := (hQ 0).trans (hM ⟨0, rfl⟩)
  let Mnn : ℝ≥0 := ⟨M, hM0⟩
  have hCommonLip (n : ℕ) : LipschitzOnWith (L * Mnn) (q n) (closure D) := by
    have hQN : (⟨Q n, hQ n⟩ : ℝ≥0) ≤ Mnn := hM ⟨n, rfl⟩
    exact (hLip n).weaken (mul_le_mul_of_nonneg_left hQN bot_le)
  have hUniformCauchy : UniformCauchySeqOn q atTop (closure D) :=
    uniformCauchySeqOn_of_l2_cauchy ho hb hc hn hCommonLip hMem hL2.cauchySeq
  obtain ⟨F, hFLip, hUniform⟩ := exists_uniform_lipschitz_limit hCommonLip hUniformCauchy
  have hFMem : MemLp F 2 (volume.restrict D) :=
    memLp_of_continuousOn_closure ho hb hFLip.continuousOn
  have hFL2 : Tendsto (fun n => (hMem n).toLp (q n)) atTop (𝓝 (hFMem.toLp F)) :=
    Sobolev.toLp_tendsto_of_uniform ho.measurableSet hMem hFMem
      (hUniform.mono subset_closure)
  have heqLp : hFMem.toLp F = hphiMem.toLp phi := tendsto_nhds_unique hFL2 hL2
  have heqAe : F =ᵐ[volume.restrict D] phi :=
    hFMem.coeFn_toLp.symm.trans (heqLp ▸ hphiMem.coeFn_toLp)
  have heq : EqOn F phi (closure D) :=
    DomainBasics.continuous_representatives_agree ho hFLip.continuousOn hphi heqAe
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform ε hε] with n hn
  intro x hx
  simpa only [heq hx] using hn x hx

end HotSpots.ConvexDomain
