import HotSpots.Barrel.HeatLift.PolynomialBarrelTraceControl
import HotSpots.Barrel.HeatLift.CompactLipschitzL2Contradiction

/-! Uniform control and convergence of the actual oriented polynomial-barrel
outer traces on a fixed admissible base. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  {T : ℝ} {hT : 0 < T} {u : graph B.weight}

structure UniformTraceData (A : ActualSpectralLimit B hT u)
    (phi : Space k → ℝ) where
  start : ℕ
  profile : ∀ n, TraceProfile B A (n + start)
  spectral_bound : ∀ n, A.tail.family.value (n + start) ≤ B.value + 1
  mixed_gap : ∀ n,
    B.value + 1 < (A.tail.family.p (n + start) : ℝ) / (8 * T)
  barrier_scale : ∀ n,
    2 * (B.value + 3) ^ 2 * T / A.tail.family.p (n + start) ≤ 1
  trace_bounded : BddAbove (range fun n => (profile n).traceSup)
  trace_tendsto : TendstoUniformlyOn
    (fun n => TraceProfile.outer (B := B) A (profile n)) phi atTop (closure D)
  full_bounded : ∃ M : ℝ, 0 ≤ M ∧
    ∀ n z, z ∈ closure (Barrel.domain (A.tail.family.p (n + start)) D
      (A.tail.family.R (n + start))) → |(profile n).full z| ≤ M

theorem exists_uniformTraceData (A : ActualSpectralLimit B hT u)
    (phi : Space k → ℝ) (hphi : ContinuousOn phi (closure D))
    (hrep : scalarMap B.weight u =ᵐ[B.weight.measure] phi) :
    Nonempty (UniformTraceData B A phi) := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using B.domain.2.2.1.measure_lt_top (μ := volume)⟩
  let L : ℝ := B.value + 1
  let c : ℝ := L + 2
  have hL : 0 ≤ L := by dsimp [L]; linarith [B.value_pos]
  have hc : L + 1 < c := by dsimp [c]; linarith
  have hpReal : Tendsto (fun j => (A.tail.family.p j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp A.tail.family.p_tendsto
  have hval : ∀ᶠ j in atTop, A.tail.family.value j ≤ L := by
    filter_upwards [A.data.value_tendsto.eventually
      (eventually_lt_nhds (show B.value < L by dsimp [L]; linarith))] with j hj
    exact hj.le
  have hgap : ∀ᶠ j in atTop,
      L < (A.tail.family.p j : ℝ) / (8 * T) := by
    filter_upwards [hpReal.eventually (eventually_gt_atTop (8 * T * L))] with j hj
    apply (lt_div_iff₀ (by positivity : 0 < 8 * T)).mpr
    nlinarith
  have hlarge : ∀ᶠ j in atTop,
      2 * c ^ 2 * T / A.tail.family.p j ≤ c - L - 1 := by
    filter_upwards [hpReal.eventually
      (eventually_gt_atTop (2 * c ^ 2 * T))] with j hj
    have hpj : 0 < (A.tail.family.p j : ℝ) := by
      exact_mod_cast A.tail.family.p_pos j
    have hc1 : c - L - 1 = 1 := by dsimp [c]; ring
    rw [hc1]
    exact (div_le_one hpj).mpr hj.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hval.and (hgap.and hlarge))
  let P : ∀ n, TraceProfile B A (n + N) := fun n =>
    Classical.choice (exists_traceProfile B A (n + N))
  let q : ℕ → Space k → ℝ := fun n =>
    TraceProfile.outer (B := B) A (P n)
  let a : ℕ → Space k → ℝ := fun n =>
    TraceProfile.average (B := B) A (P n)
  let Q : ℕ → ℝ := fun n => (P n).traceSup
  let Kreal : ℝ := 2 * Real.sqrt (Real.exp 1 * L) * Real.exp (c * T)
  have hK : 0 ≤ Kreal := by dsimp [Kreal]; positivity
  let K : ℝ≥0 := ⟨Kreal, hK⟩
  let eps : ℕ → ℝ := fun n => Kreal *
    Real.sqrt (2 * T / A.tail.family.p (n + N))
  have htail (n : ℕ) : A.tail.family.value (n + N) ≤ L ∧
      L < (A.tail.family.p (n + N) : ℝ) / (8 * T) ∧
      2 * c ^ 2 * T / A.tail.family.p (n + N) ≤ c - L - 1 :=
    hN (n + N) (Nat.le_add_left N n)
  have hQpos (n : ℕ) : 0 < Q n := by
    exact TraceProfile.traceSup_pos B A (P n) hT hL hc
      (htail n).2.1 (htail n).2.2 (htail n).1
  have hcoefficient (n : ℕ) :
      Real.sqrt (Real.exp 1 * A.tail.family.value (n + N)) *
          B.fullEssential A (n + N) * 2 ≤ Kreal * Q n := by
    have hsqrt : Real.sqrt (Real.exp 1 * A.tail.family.value (n + N)) ≤
        Real.sqrt (Real.exp 1 * L) := by
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (htail n).1
        (Real.exp_pos 1).le)
    have hfull := TraceProfile.fullEssential_le_traceSup B A (P n) hT hL hc
      (htail n).2.1 (htail n).2.2 (htail n).1
    have hs0 := Real.sqrt_nonneg (Real.exp 1 * A.tail.family.value (n + N))
    have hsL0 := Real.sqrt_nonneg (Real.exp 1 * L)
    have he0 := (Real.exp_pos (c * T)).le
    have hq0 := (hQpos n).le
    calc
      Real.sqrt (Real.exp 1 * A.tail.family.value (n + N)) *
          B.fullEssential A (n + N) * 2 ≤
          Real.sqrt (Real.exp 1 * A.tail.family.value (n + N)) *
            (Real.exp (c * T) * Q n) * 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfull hs0) (by norm_num)
      _ ≤ Real.sqrt (Real.exp 1 * L) * (Real.exp (c * T) * Q n) * 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt (mul_nonneg he0 hq0)) (by norm_num)
      _ = Kreal * Q n := by dsimp [Kreal]; ring
  have hLip (n : ℕ) :
      LipschitzOnWith (K * ⟨Q n, (hQpos n).le⟩) (q n) (closure D) := by
    apply (P n).outer_lipschitz.weaken
    change Real.sqrt (Real.exp 1 * A.tail.family.value (n + N)) *
      B.fullEssential A (n + N) * 2 ≤ Kreal * Q n
    exact hcoefficient n
  have hqMem (n : ℕ) : MemLp (q n) 2 (volume.restrict D) :=
    (P n).outer_memLp_volume
  have haMem (n : ℕ) : MemLp (a n) 2 (volume.restrict D) :=
    memLp_of_continuousOn_closure B.domain.2.1 B.domain.2.2.1
      (P n).average_lipschitz.continuousOn
  have havgLp (n : ℕ) : (haMem n).toLp (a n) =
      B.weight.toBase ℝ (scalarMap B.weight
        (A.tail.family.average (n + N) (A.data.eigenfunction (n + N)))) := by
    apply Lp.ext
    filter_upwards [(haMem n).coeFn_toLp,
      B.weight.toBase_ae ℝ (scalarMap B.weight
        (A.tail.family.average (n + N) (A.data.eigenfunction (n + N)))),
      B.weight.ae_iff.mp (P n).average_rep] with x ha hbase hav
    rw [ha, hbase, hav]
  have havgTendsto : Tendsto (fun n => (haMem n).toLp (a n)) atTop
      (𝓝 (B.weight.toBase ℝ (scalarMap B.weight u))) := by
    have h := A.data.ordinary_limit.comp (tendsto_add_atTop_nat N)
    exact h.congr' (Eventually.of_forall fun n => havgLp n |>.symm)
  obtain ⟨Mavg, hMavg⟩ :=
    (Metric.isBounded_range_of_tendsto _ havgTendsto).exists_norm_le
  have hMavg0 : 0 ≤ Mavg := (norm_nonneg ((haMem 0).toLp (a 0))).trans
    (hMavg ((haMem 0).toLp (a 0)) ⟨0, rfl⟩)
  have haBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖(haMem n).toLp (a n)‖ ≤ M :=
    ⟨Mavg, hMavg0, fun n => hMavg ((haMem n).toLp (a n)) ⟨n, rfl⟩⟩
  have heps0 : Tendsto eps atTop (𝓝 0) := by
    have hpShift := A.tail.family.p_tendsto.comp (tendsto_add_atTop_nat N)
    have hdiv := (tendsto_const_div_atTop_nhds_zero_nat (2 * T)).comp hpShift
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    simpa only [Function.comp_apply, eps, Real.sqrt_zero, mul_zero] using
      hsqrt.const_mul Kreal
  have heps (n : ℕ) : 0 ≤ eps n := by dsimp [eps]; positivity
  have herror (n : ℕ) (x : Space k) (hx : x ∈ D) :
      |q n x - a n x| ≤ eps n * Q n := by
    have hraw := TraceProfile.outer_average_error B A (P n) hx
    have hpj : 0 < (A.tail.family.p (n + N) : ℝ) := by
      exact_mod_cast A.tail.family.p_pos (n + N)
    have hfrac : (A.tail.family.C (n + N) : ℝ) /
        ((A.tail.family.p (n + N) : ℝ) + 1) ≤
        Real.sqrt (2 * T / A.tail.family.p (n + N)) := by
      calc
        (A.tail.family.C (n + N) : ℝ) /
            ((A.tail.family.p (n + N) : ℝ) + 1) ≤
            (A.tail.family.C (n + N) : ℝ) /
              A.tail.family.p (n + N) := by
          exact div_le_div_of_nonneg_left (by positivity) hpj
            (by linarith : (A.tail.family.p (n + N) : ℝ) ≤
              (A.tail.family.p (n + N) : ℝ) + 1)
        _ = Real.sqrt (2 * T / A.tail.family.p (n + N)) :=
          radius_scale_quotient (A.tail.family.p_pos (n + N)) hT.le
    calc
      |q n x - a n x| ≤
          (Real.sqrt (Real.exp 1 * A.tail.family.value (n + N)) *
            B.fullEssential A (n + N) * 2) *
              ((A.tail.family.C (n + N) : ℝ) /
                ((A.tail.family.p (n + N) : ℝ) + 1)) := by
        change |q n x - a n x| ≤
          Real.sqrt (Real.exp 1 * A.tail.family.value (n + N)) *
            B.fullEssential A (n + N) * 2 *
              (A.tail.family.C (n + N) : ℝ) /
                ((A.tail.family.p (n + N) : ℝ) + 1) at hraw
        convert hraw using 1 <;> ring
      _ ≤ (Kreal * Q n) *
          Real.sqrt (2 * T / A.tail.family.p (n + N)) :=
        mul_le_mul (hcoefficient n) hfrac (by positivity)
          (mul_nonneg hK (hQpos n).le)
      _ = eps n * Q n := by dsimp [eps]; ring
  have hQbounded : BddAbove (range Q) :=
    ConvexDomain.trace_sup_bounded_of_average_l2 B.domain.2.1 B.domain.2.2.1
      B.domain.2.2.2 B.domain.1 q a Q K eps hQpos
      (fun n => (P n).traceSup_attained) hLip hqMem haMem haBound heps heps0 herror
  have hphiMem : MemLp phi 2 (volume.restrict D) :=
    memLp_of_continuousOn_closure B.domain.2.1 B.domain.2.2.1 hphi
  have hlimitEq : B.weight.toBase ℝ (scalarMap B.weight u) = hphiMem.toLp phi := by
    apply Lp.ext
    filter_upwards [B.weight.toBase_ae ℝ (scalarMap B.weight u),
      B.weight.ae_iff.mp hrep, hphiMem.coeFn_toLp] with x hbase hu hphi'
    rw [hbase, hu, hphi']
  have havgPhi : Tendsto (fun n => (haMem n).toLp (a n)) atTop
      (𝓝 (hphiMem.toLp phi)) := hlimitEq ▸ havgTendsto
  have hQbounded' := hQbounded
  obtain ⟨MQ, hMQ⟩ := hQbounded'
  have hMQ0 : 0 ≤ MQ := (hQpos 0).le.trans (hMQ ⟨0, rfl⟩)
  have hdiffNorm (n : ℕ) :
      ‖(hqMem n).toLp (q n) - (haMem n).toLp (a n)‖ ≤
        ((measureUnivNNReal (volume.restrict D) ^
          (2 : ENNReal).toReal⁻¹ : ℝ≥0) : ℝ) * (eps n * MQ) := by
    apply Lp.norm_le_of_ae_bound (mul_nonneg (heps n) hMQ0)
    filter_upwards [(hqMem n).coeFn_toLp, (haMem n).coeFn_toLp,
      Lp.coeFn_sub ((hqMem n).toLp (q n)) ((haMem n).toLp (a n)),
      ae_restrict_mem B.domain.2.1.measurableSet] with x hq ha hsub hx
    rw [hsub, Pi.sub_apply, hq, ha, Real.norm_eq_abs]
    exact (herror n x hx).trans (mul_le_mul_of_nonneg_left
      (hMQ ⟨n, rfl⟩) (heps n))
  have hdiff0 : Tendsto (fun n =>
      (hqMem n).toLp (q n) - (haMem n).toLp (a n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (Eventually.of_forall hdiffNorm)
    simpa only [mul_zero, zero_mul] using
      ((heps0.mul_const MQ).const_mul
        (((measureUnivNNReal (volume.restrict D) ^
          (2 : ENNReal).toReal⁻¹ : ℝ≥0) : ℝ)))
  have hqPhi : Tendsto (fun n => (hqMem n).toLp (q n)) atTop
      (𝓝 (hphiMem.toLp phi)) := by
    have := hdiff0.add havgPhi
    simpa only [sub_add_cancel, zero_add] using this
  have htraceTendsto := ConvexDomain.relative_lipschitz_l2_tendsto_uniformly
    B.domain.2.1 B.domain.2.2.1 B.domain.2.2.2 B.domain.1 q Q K
    (fun n => (hQpos n).le) hQbounded hLip hqMem phi hphi hphiMem hqPhi
  have hQbounded'' := hQbounded
  obtain ⟨Mtrace, hMtrace⟩ := hQbounded''
  let Mfull := Real.exp (c * T) * max Mtrace 0
  have hMfull : 0 ≤ Mfull := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hfull (n : ℕ) (z : Space (k + A.tail.family.p (n + N)))
      (hz : z ∈ closure (Barrel.domain (A.tail.family.p (n + N)) D
        (A.tail.family.R (n + N)))) : |(P n).full z| ≤ Mfull := by
    have hb := TraceProfile.full_pointwise_le_traceSup B A (P n) hT hL hc
      (htail n).2.1 (htail n).2.2 (htail n).1 z hz
    exact hb.trans (mul_le_mul_of_nonneg_left
      ((hMtrace ⟨n, rfl⟩).trans (le_max_left _ _)) (Real.exp_pos _).le)
  exact ⟨⟨N, P, (fun n => (htail n).1), (fun n => (htail n).2.1),
    (fun n => by
      have h := (htail n).2.2
      change 2 * (B.value + 3) ^ 2 * T /
          A.tail.family.p (n + N) ≤ 1
      dsimp only [L, c] at h
      convert h using 1 <;> ring), hQbounded, htraceTendsto,
    ⟨Mfull, hMfull, hfull⟩⟩⟩

end HotSpots.Barrel.PolynomialBase
