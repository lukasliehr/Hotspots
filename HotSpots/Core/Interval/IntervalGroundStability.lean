import HotSpots.Core.Interval.IntervalPerturbedGround
import HotSpots.Core.Interval.SecondOrderSystem

/-! A uniform Gronwall estimate for the actual normalized mixed ground
and its first derivative as the quadratic potential tends to zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.IntervalPerturbation

open IntervalODE

def groundState {A : ℝ} (hA : 0 < A) (a ε : ℝ) : ℝ → ℝ × ℝ :=
  derivativeState A (ground hA a ε).value

theorem groundState_continuous {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    ContinuousOn (groundState hA a ε) (Icc 0 A) :=
  derivativeState_continuous hA (ground hA a ε).smooth

theorem groundState_derivative {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    ∀ t ∈ Icc 0 A, HasDerivWithinAt (groundState hA a ε)
      (secondOrderSystem (a + 2 * ε * t) (mixedValue hA a ε 0) (groundState hA a ε t)) (Icc 0 A) t :=
  derivativeState_hasDerivWithinAt hA (ground hA a ε).smooth (ground_equation hA a ε)

theorem groundState_right {A : ℝ} (hA : 0 < A) (a ε : ℝ) : groundState hA a ε A = (1, 0) :=
  Prod.ext (ground hA a ε).normalized (ground hA a ε).right_neumann

def coefficientError {A : ℝ} (hA : 0 < A) (a ε : ℝ) : ℝ :=
  |mixedValue hA a ε 0 - mixedValue hA a 0 0| + 2 * |ε| * A

theorem coefficientError_nonneg {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    0 ≤ coefficientError hA a ε := by
  unfold coefficientError
  positivity

theorem coefficientError_tendsto {A : ℝ} (hA : 0 < A) (a : ℝ) :
    Tendsto (coefficientError hA a) (𝓝[≥] 0) (𝓝 0) := by
  have hval := ((mixedValue_tendsto hA a 0).sub
    (tendsto_const_nhds (x := mixedValue hA a 0 0))).abs
  have hε : Tendsto (fun ε : ℝ => |ε|) (𝓝[≥] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  unfold coefficientError
  simpa only [sub_self, abs_zero, mul_zero, zero_mul, zero_add] using
    hval.add ((hε.const_mul 2).mul_const A)

theorem ground_system_difference {A : ℝ} (hA : 0 < A) (a ε : ℝ) {t : ℝ} (ht : t ∈ Icc 0 A) :
    ‖secondOrderSystem (a + 2 * ε * t) (mixedValue hA a ε 0) -
      secondOrderSystem a (mixedValue hA a 0 0)‖ ≤ coefficientError hA a ε := by
  apply (secondOrderSystem_sub_norm _ _ _ _).trans
  have he : a + 2 * ε * t - a = 2 * ε * t := by ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ht.1]
  unfold coefficientError
  nlinarith [abs_nonneg ε, ht.2]

theorem ground_system_bound {A ε ε₀ L : ℝ} (hA : 0 < A) (a : ℝ)
    (hε : ε ∈ Icc 0 ε₀) (hL : mixedValue hA a ε 0 ≤ L) {t : ℝ} (ht : t ∈ Icc 0 A) :
    ‖secondOrderSystem (a + 2 * ε * t) (mixedValue hA a ε 0)‖ ≤
      1 + L + |a| + 2 * ε₀ * A := by
  apply (secondOrderSystem_norm _ _).trans
  rw [abs_of_nonneg (mixedValue_nonneg hA a ε 0)]
  have hmul : 0 ≤ 2 * ε * t := mul_nonneg (mul_nonneg (by norm_num) hε.1) ht.1
  have htr := abs_add_le a (2 * ε * t)
  rw [abs_of_nonneg hmul] at htr
  have hprod : ε * t ≤ ε₀ * A := mul_le_mul hε.2 ht.2 ht.1 (hε.1.trans hε.2)
  nlinarith

theorem uniform_groundState_estimate {A : ℝ} (hA : 0 < A) (a : ℝ) :
    ∃ ε₀ K M : ℝ, 0 < ε₀ ∧ 0 < K ∧ 0 < M ∧
      ∀ ε ∈ Icc 0 ε₀, ∀ t ∈ Icc 0 A,
        ‖groundState hA a ε t - groundState hA a 0 t‖ ≤
          gronwallBound 0 K (coefficientError hA a ε * M) A := by
  obtain ⟨ε₀, L, γ, hε₀, hL, _hγ, hb⟩ := uniform_mixed_gap hA a
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (groundState_continuous hA a 0)
  let M := max C 0 + 1
  let K := 1 + L + |a| + 2 * ε₀ * A
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨ε₀, K, M, hε₀, hK, hM, ?_⟩
  intro ε hε t ht
  have hbase : ∀ s ∈ Icc 0 A, HasDerivWithinAt (groundState hA a 0)
      (secondOrderSystem a (mixedValue hA a 0 0) (groundState hA a 0 s)) (Icc 0 A) s := by
    simpa only [mul_zero, zero_mul, add_zero] using groundState_derivative hA a 0
  have h := linear_system_difference_bound (groundState_continuous hA a ε) (groundState_continuous hA a 0)
    (groundState_derivative hA a ε) hbase (by rw [groundState_right, groundState_right])
    hK.le (coefficientError_nonneg hA a ε) hM.le
    (fun s hs => ground_system_bound hA a hε (hb ε hε).1 hs)
    (fun s hs => ground_system_difference hA a ε hs)
    (fun s hs => (hC s hs).trans (by dsimp [M]; linarith [le_max_left C 0])) t ht
  simpa only [sub_zero] using h

end HotSpots.IntervalPerturbation
