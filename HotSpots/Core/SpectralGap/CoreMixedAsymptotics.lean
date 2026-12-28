import HotSpots.Core.SpectralGap.CoreMixedComparison
import HotSpots.Core.SpectralGap.CoreExceptionalMass

/-! Exponential eigenvalue error and convergence from the exact two-sided comparison. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.CoreMixed

def baselineSequence (D : ℝ) (n : ℕ) : ℝ := baseline IntervalBaseline.length_pos (D / (n : ℝ))

theorem baselineSequence_tendsto {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (baselineSequence D) atTop (𝓝 IntervalBaseline.eigenvalue) := by
  apply IntervalPerturbation.mixed_ground_tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat D,
    Eventually.of_forall fun n => div_nonneg hD (Nat.cast_nonneg n)⟩

theorem comparison_error {l v p : ℝ} (hp : p ≤ 1 / 2) (hlo : l ≤ v)
    (hhi : v ≤ l / (1 - p)) : 0 ≤ v - l ∧ v - l ≤ 2 * l * p := by
  have hden : 0 < 1 - p := by linarith
  have hh := (le_div_iff₀ hden).mp hhi
  have hd : 0 ≤ v - l := sub_nonneg.mpr hlo
  refine ⟨hd, ?_⟩
  nlinarith [mul_nonneg hd (show 0 ≤ 1 / 2 - p by linarith)]

theorem mass_tendsto {p : ℕ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ C * Real.exp (-c * n)) :
    Tendsto p atTop (𝓝 0) :=
  squeeze_zero' (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2) (CoreMass.exponential_tendsto C hc)

theorem eigenvalue_exponential_error {D C c : ℝ} (hD : 0 ≤ D) (hC : 0 < C) (hc : 0 < c)
    {p v : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ C * Real.exp (-c * n))
    (hv : ∀ᶠ n in atTop, p n < 1 → baselineSequence D n ≤ v n ∧
      v n ≤ baselineSequence D n / (1 - p n)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n in atTop,
      0 ≤ v n - baselineSequence D n ∧
        v n - baselineSequence D n ≤ C' * Real.exp (-c * n) := by
  let L := |IntervalBaseline.eigenvalue| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLlim : IntervalBaseline.eigenvalue < L := by
    dsimp [L]
    linarith [le_abs_self IntervalBaseline.eigenvalue]
  refine ⟨2 * L * C, mul_pos (mul_pos (by norm_num) hL) hC, ?_⟩
  filter_upwards [hp, hv, (mass_tendsto hc hp).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (baselineSequence_tendsto hD).eventually (eventually_lt_nhds hLlim)] with n hpn hvn hhalf hLn
  have hvn' := hvn (by linarith)
  have he := comparison_error hhalf.le hvn'.1 hvn'.2
  refine ⟨he.1, he.2.trans ?_⟩
  calc
    2 * baselineSequence D n * p n ≤ 2 * L * p n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLn.le (by norm_num)) hpn.1
    _ ≤ 2 * L * (C * Real.exp (-c * n)) :=
      mul_le_mul_of_nonneg_left hpn.2 (mul_nonneg (by norm_num) hL.le)
    _ = _ := by ring

theorem eigenvalue_tendsto {D C c : ℝ} (hD : 0 ≤ D) (hC : 0 < C) (hc : 0 < c)
    {p v : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ C * Real.exp (-c * n))
    (hv : ∀ᶠ n in atTop, p n < 1 → baselineSequence D n ≤ v n ∧
      v n ≤ baselineSequence D n / (1 - p n)) :
    Tendsto v atTop (𝓝 IntervalBaseline.eigenvalue) := by
  obtain ⟨C', _, he⟩ := eigenvalue_exponential_error hD hC hc hp hv
  have hd : Tendsto (fun n => v n - baselineSequence D n) atTop (𝓝 0) :=
    squeeze_zero' (he.mono fun _ h => h.1) (he.mono fun _ h => h.2) (CoreMass.exponential_tendsto C' hc)
  simpa only [sub_add_cancel, zero_add] using hd.add (baselineSequence_tendsto hD)

end HotSpots.CoreMixed
