import HotSpots.Core.SpectralGap.CoreMixedActual
import HotSpots.Core.Interval.IntervalUniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The conditional product-projection step with its reaction factor left in place.

The exact operator identity is proved for bounded fiber operators.  The rank-one interval
projection is controlled from its positive normalization denominator, while the final theorem
derives the product estimate from the interval remainder, transverse mixing, and average
contraction bounds.  Its error is the explicit sum
`n^(-gamma*K) + n^(1/2-2*K) + log(n)*exp(-c*n)` and is proved to tend to zero for `K > 1`. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.ProductProjection

def rankOneProjection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (average : E →L[ℝ] ℝ) (phi : E) (denom : ℝ) : E →L[ℝ] E :=
  (denom⁻¹ • average).smulRight phi

theorem rankOneProjection_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (average : E →L[ℝ] ℝ) (phi : E) (denom : ℝ) (f : E) :
    rankOneProjection average phi denom f = (average f / denom) • phi := by
  simp [rankOneProjection, div_eq_mul_inv, mul_comm]

theorem rankOneProjection_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (average : E →L[ℝ] ℝ) (phi : E) (denom : ℝ) (Pi : E →L[ℝ] E) (u : E) :
    (rankOneProjection average phi denom).comp Pi u =
      (average (Pi u) / denom) • phi := by
  rw [ContinuousLinearMap.comp_apply, rankOneProjection_apply]

theorem rankOneProjection_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (average : E →L[ℝ] ℝ) (phi : E) {a denom : ℝ}
    (ha : 0 < a) (hdenom : a ≤ denom) (haverage : ‖average‖ ≤ 1) (hphi : ‖phi‖ ≤ 1) :
    ‖rankOneProjection average phi denom‖ ≤ a⁻¹ := by
  rw [rankOneProjection, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (ha.trans_le hdenom)]
  have hdinv : denom⁻¹ ≤ a⁻¹ := by exact inv_anti₀ ha hdenom
  have hdenomInv : 0 ≤ denom⁻¹ := inv_nonneg.mpr (ha.le.trans hdenom)
  have havg : denom⁻¹ * ‖average‖ ≤ denom⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left haverage hdenomInv
  calc
    denom⁻¹ * ‖average‖ * ‖phi‖ ≤ denom⁻¹ * 1 * 1 :=
      mul_le_mul havg hphi (norm_nonneg _) (mul_nonneg hdenomInv (by norm_num))
    _ = denom⁻¹ := by ring
    _ ≤ a⁻¹ := hdinv

theorem reaction_projection_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S Q P Pi : E →L[ℝ] E) (lambda lambdaE delta t : ℝ)
    (hlambda : lambda = lambdaE + delta) :
    Real.exp (lambda * t) • S.comp Q - P.comp Pi =
      Real.exp (delta * t) • (Real.exp (lambdaE * t) • S - P).comp Q +
      Real.exp (delta * t) • P.comp (Q - Pi) +
      (Real.exp (delta * t) - 1) • P.comp Pi := by
  ext u
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [hlambda, add_mul, Real.exp_add]
  module

theorem reaction_projection_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S Q P Pi : E →L[ℝ] E) (u : E) (lambda lambdaE delta t A B M : ℝ)
    (hlambda : lambda = lambdaE + delta)
    (hR : ‖(Real.exp (lambdaE * t) • S - P) (Q u)‖ ≤ A)
    (hQ : ‖P ((Q - Pi) u)‖ ≤ B) (hPi : ‖P (Pi u)‖ ≤ M) :
    ‖Real.exp (lambda * t) • S (Q u) - P (Pi u)‖ ≤
      Real.exp (delta * t) * A + Real.exp (delta * t) * B +
        |Real.exp (delta * t) - 1| * M := by
  have hid := congrArg (fun T : E →L[ℝ] E => T u)
    (reaction_projection_identity S Q P Pi lambda lambdaE delta t hlambda)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply] at hid
  rw [hid]
  calc
    ‖Real.exp (delta * t) • (Real.exp (lambdaE * t) • S - P) (Q u) +
          Real.exp (delta * t) • P ((Q - Pi) u) +
          (Real.exp (delta * t) - 1) • P (Pi u)‖ ≤
        (‖Real.exp (delta * t) • (Real.exp (lambdaE * t) • S - P) (Q u)‖ +
          ‖Real.exp (delta * t) • P ((Q - Pi) u)‖) +
          ‖(Real.exp (delta * t) - 1) • P (Pi u)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ = Real.exp (delta * t) * ‖(Real.exp (lambdaE * t) • S - P) (Q u)‖ +
          Real.exp (delta * t) * ‖P ((Q - Pi) u)‖ +
          |Real.exp (delta * t) - 1| * ‖P (Pi u)‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (delta * t) * A + Real.exp (delta * t) * B +
          |Real.exp (delta * t) - 1| * M := by
      gcongr <;> positivity

theorem interval_time_substitution {gamma K : ℝ} {n : ℕ} (hn : 0 < n) :
    Real.exp (-gamma * (K * Real.log (n : ℝ))) = (n : ℝ) ^ (-gamma * K) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  congr 1
  ring

theorem transverse_time_substitution {K : ℝ} {n : ℕ} (hn : 0 < n) :
    Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ))) =
      (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Nat.cast_pos.mpr hn),
    Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), ← Real.exp_add]
  congr 1
  ring

theorem log_mul_exponential_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) * Real.exp (-c * n)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-c * n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp
        tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ htop
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (Nat.cast_nonneg n)) (Real.exp_pos _).le

theorem reaction_timescale_tendsto {delta : ℕ → ℝ} {C c K : ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hdelta : ∀ᶠ n in atTop, 0 ≤ delta n ∧ delta n ≤ C * Real.exp (-c * n)) :
    Tendsto (fun n : ℕ => delta n * (K * Real.log (n : ℝ))) atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun n : ℕ => (C * K) * (Real.log (n : ℝ) * Real.exp (-c * n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (log_mul_exponential_tendsto hc).const_mul (C * K)
  apply squeeze_zero' _ _ hupper
  · filter_upwards [hdelta, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    exact mul_nonneg hn.1 (mul_nonneg hK.le (Real.log_nonneg (by exact_mod_cast hn1)))
  · filter_upwards [hdelta, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have ht : 0 ≤ K * Real.log (n : ℝ) :=
      mul_nonneg hK.le (Real.log_nonneg (by exact_mod_cast hn1))
    calc
      delta n * (K * Real.log (n : ℝ)) ≤
          (C * Real.exp (-c * n)) * (K * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hn.2 ht
      _ = (C * K) * (Real.log (n : ℝ) * Real.exp (-c * n)) := by ring

def projectionRate (gamma c K : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-gamma * K) + (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) +
    Real.log (n : ℝ) * Real.exp (-c * n)

theorem projectionRate_tendsto {gamma c K : ℝ} (hgamma : 0 < gamma) (hc : 0 < c)
    (hK : 1 < K) : Tendsto (projectionRate gamma c K) atTop (𝓝 0) := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hfirst : Tendsto (fun n : ℕ => (n : ℝ) ^ (-gamma * K)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (mul_pos hgamma hK0)).comp tendsto_natCast_atTop_atTop
  have hexp : 0 < 2 * K - (1 : ℝ) / 2 := by linarith
  have hsecond : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop using 1 with n
    · funext n
      change (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) = (n : ℝ) ^ (-(2 * K - (1 : ℝ) / 2))
      congr 1
      ring
  change Tendsto (fun n : ℕ =>
    (n : ℝ) ^ (-gamma * K) + (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) +
      Real.log (n : ℝ) * Real.exp (-c * n)) atTop (𝓝 0)
  simpa only [zero_add] using
    (hfirst.add hsecond).add (log_mul_exponential_tendsto hc)

theorem product_projection_of_projected_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S Q P Pi : ℕ → E →L[ℝ] E) (u : ℕ → E)
    (lambda lambdaE delta : ℕ → ℝ) {A B M C gamma c K : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hgamma : 0 < gamma) (hc : 0 < c) (hK : 1 < K)
    (hlambda : ∀ n, lambda n = lambdaE n + delta n)
    (hdelta : ∀ᶠ n in atTop, 0 ≤ delta n ∧ delta n ≤ C * Real.exp (-c * n))
    (hinterval : ∀ᶠ n in atTop,
      ‖(Real.exp (lambdaE n * (K * Real.log (n : ℝ))) • S n - P n) (Q n (u n))‖ ≤
        A * Real.exp (-gamma * (K * Real.log (n : ℝ))))
    (htransverse : ∀ᶠ n in atTop,
      ‖P n ((Q n - Pi n) (u n))‖ ≤
        B * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ))))
    (hprojection : ∀ᶠ n in atTop, ‖P n (Pi n (u n))‖ ≤ M) :
    ∃ C' : ℝ, 0 < C' ∧
      Tendsto (fun n : ℕ => C' * projectionRate gamma c K n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ‖Real.exp (lambda n * (K * Real.log (n : ℝ))) • S n (Q n (u n)) -
            P n (Pi n (u n))‖ ≤ C' * projectionRate gamma c K n := by
  let C' := 1 + Real.exp 1 * A + Real.exp 1 * B + 2 * M * C * K
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hC' : 0 < C' := by
    dsimp [C']
    positivity
  refine ⟨C', hC', ?_, ?_⟩
  · simpa only [mul_zero] using (projectionRate_tendsto hgamma hc hK).const_mul C'
  have hscale := reaction_timescale_tendsto hc hK0 hdelta
  have hscale_lt : ∀ᶠ n in atTop,
      delta n * (K * Real.log (n : ℝ)) < 1 :=
    hscale.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hdelta, hinterval, htransverse, hprojection, hscale_lt,
    eventually_ge_atTop (1 : ℕ)] with n hdn hRn hQn hPn hscale1 hn
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have htime : 0 ≤ K * Real.log (n : ℝ) := mul_nonneg hK0.le hlog
  have hscale0 : 0 ≤ delta n * (K * Real.log (n : ℝ)) := mul_nonneg hdn.1 htime
  have hscaleLe : delta n * (K * Real.log (n : ℝ)) ≤ 1 := hscale1.le
  have hexp : Real.exp (delta n * (K * Real.log (n : ℝ))) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hscaleLe
  have habsScale : |delta n * (K * Real.log (n : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg hscale0]
    exact hscaleLe
  have habsExp : |Real.exp (delta n * (K * Real.log (n : ℝ))) - 1| ≤
      2 * (delta n * (K * Real.log (n : ℝ))) := by
    exact (Real.abs_exp_sub_one_le habsScale).trans_eq (by rw [abs_of_nonneg hscale0])
  have hscaleUpper : delta n * (K * Real.log (n : ℝ)) ≤
      (C * K) * (Real.log (n : ℝ) * Real.exp (-c * n)) := by
    calc
      delta n * (K * Real.log (n : ℝ)) ≤
          (C * Real.exp (-c * n)) * (K * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hdn.2 htime
      _ = _ := by ring
  have hbase := reaction_projection_bound (S n) (Q n) (P n) (Pi n) (u n)
    (lambda n) (lambdaE n) (delta n) (K * Real.log (n : ℝ))
    (A * Real.exp (-gamma * (K * Real.log (n : ℝ))))
    (B * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ)))) M
    (hlambda n) hRn hQn hPn
  have hr : 0 ≤ (n : ℝ) ^ (-gamma * K) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hq : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hs : 0 ≤ Real.log (n : ℝ) * Real.exp (-c * n) :=
    mul_nonneg hlog (Real.exp_pos _).le
  have hfirst :
      Real.exp (delta n * (K * Real.log (n : ℝ))) *
          (A * Real.exp (-gamma * (K * Real.log (n : ℝ)))) ≤
        (Real.exp 1 * A) * (n : ℝ) ^ (-gamma * K) := by
    rw [interval_time_substitution hnpos]
    calc
      Real.exp (delta n * (K * Real.log (n : ℝ))) *
          (A * (n : ℝ) ^ (-gamma * K)) ≤
          Real.exp 1 * (A * (n : ℝ) ^ (-gamma * K)) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg hA hr)
      _ = _ := by ring
  have hsecond :
      Real.exp (delta n * (K * Real.log (n : ℝ))) *
          (B * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ)))) ≤
        (Real.exp 1 * B) * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) := by
    rw [mul_assoc B, transverse_time_substitution hnpos]
    calc
      Real.exp (delta n * (K * Real.log (n : ℝ))) *
          (B * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K)) ≤
          Real.exp 1 * (B * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K)) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg hB hq)
      _ = _ := by ring
  have hthird :
      |Real.exp (delta n * (K * Real.log (n : ℝ))) - 1| * M ≤
        (2 * M * C * K) * (Real.log (n : ℝ) * Real.exp (-c * n)) := by
    calc
      |Real.exp (delta n * (K * Real.log (n : ℝ))) - 1| * M ≤
          (2 * (delta n * (K * Real.log (n : ℝ)))) * M :=
        mul_le_mul_of_nonneg_right habsExp hM
      _ ≤ (2 * ((C * K) * (Real.log (n : ℝ) * Real.exp (-c * n)))) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscaleUpper (by norm_num)) hM
      _ = _ := by ring
  have hCoeffFirst : Real.exp 1 * A ≤ C' := by
    dsimp [C']
    nlinarith [mul_nonneg (Real.exp_pos 1).le hB,
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM) hC) hK0.le]
  have hCoeffSecond : Real.exp 1 * B ≤ C' := by
    dsimp [C']
    nlinarith [mul_nonneg (Real.exp_pos 1).le hA,
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM) hC) hK0.le]
  have hCoeffThird : 2 * M * C * K ≤ C' := by
    dsimp [C']
    nlinarith [mul_nonneg (Real.exp_pos 1).le hA, mul_nonneg (Real.exp_pos 1).le hB]
  calc
    ‖Real.exp (lambda n * (K * Real.log (n : ℝ))) • S n (Q n (u n)) -
        P n (Pi n (u n))‖ ≤
        Real.exp (delta n * (K * Real.log (n : ℝ))) *
            (A * Real.exp (-gamma * (K * Real.log (n : ℝ)))) +
          Real.exp (delta n * (K * Real.log (n : ℝ))) *
            (B * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ)))) +
          |Real.exp (delta n * (K * Real.log (n : ℝ))) - 1| * M := hbase
    _ ≤ (Real.exp 1 * A) * (n : ℝ) ^ (-gamma * K) +
          (Real.exp 1 * B) * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) +
          (2 * M * C * K) * (Real.log (n : ℝ) * Real.exp (-c * n)) :=
      add_le_add (add_le_add hfirst hsecond) hthird
    _ ≤ C' * (n : ℝ) ^ (-gamma * K) +
          C' * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * K) +
          C' * (Real.log (n : ℝ) * Real.exp (-c * n)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hCoeffFirst hr)
        (mul_le_mul_of_nonneg_right hCoeffSecond hq))
        (mul_le_mul_of_nonneg_right hCoeffThird hs)
    _ = C' * projectionRate gamma c K n := by
      rw [projectionRate]
      ring

theorem product_projection_explicit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S Q P Pi : ℕ → E →L[ℝ] E) (u : ℕ → E)
    (lambda lambdaE delta : ℕ → ℝ) {A P0 CQ C gamma c K : ℝ}
    (hA : 0 ≤ A) (hP0 : 0 ≤ P0) (hCQ : 0 ≤ CQ) (hC : 0 ≤ C)
    (hgamma : 0 < gamma) (hc : 0 < c) (hK : 1 < K)
    (hlambda : ∀ n, lambda n = lambdaE n + delta n)
    (hdelta : ∀ᶠ n in atTop, 0 ≤ delta n ∧ delta n ≤ C * Real.exp (-c * n))
    (hinterval : ∀ᶠ n in atTop,
      ‖(Real.exp (lambdaE n * (K * Real.log (n : ℝ))) • S n - P n) (Q n (u n))‖ ≤
        A * Real.exp (-gamma * (K * Real.log (n : ℝ))))
    (hPnorm : ∀ᶠ n in atTop, ‖P n‖ ≤ P0)
    (htransverse : ∀ᶠ n in atTop,
      ‖(Q n - Pi n) (u n)‖ ≤
        CQ * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ))))
    (haverage : ∀ᶠ n in atTop, ‖Pi n (u n)‖ ≤ 1) :
    ∃ C' : ℝ, 0 < C' ∧
      Tendsto (fun n : ℕ => C' * projectionRate gamma c K n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ‖Real.exp (lambda n * (K * Real.log (n : ℝ))) • S n (Q n (u n)) -
            P n (Pi n (u n))‖ ≤ C' * projectionRate gamma c K n := by
  have hprojectedTransverse : ∀ᶠ n in atTop,
      ‖P n ((Q n - Pi n) (u n))‖ ≤
        (P0 * CQ) * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ))) := by
    filter_upwards [hPnorm, htransverse] with n hPn hQn
    calc
      ‖P n ((Q n - Pi n) (u n))‖ ≤ ‖P n‖ * ‖(Q n - Pi n) (u n)‖ :=
        (P n).le_opNorm _
      _ ≤ P0 * (CQ * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ)))) := by
        gcongr
      _ = (P0 * CQ) * Real.sqrt n * Real.exp (-2 * (K * Real.log (n : ℝ))) := by ring
  have hprojectedAverage : ∀ᶠ n in atTop, ‖P n (Pi n (u n))‖ ≤ P0 := by
    filter_upwards [hPnorm, haverage] with n hPn hPin
    calc
      ‖P n (Pi n (u n))‖ ≤ ‖P n‖ * ‖Pi n (u n)‖ := (P n).le_opNorm _
      _ ≤ P0 * 1 := mul_le_mul hPn hPin (norm_nonneg _) hP0
      _ = P0 := mul_one _
  exact product_projection_of_projected_bounds S Q P Pi u lambda lambdaE delta
    hA (mul_nonneg hP0 hCQ) hP0 hC hgamma hc hK hlambda hdelta hinterval
    hprojectedTransverse hprojectedAverage

end HotSpots.ProductProjection
