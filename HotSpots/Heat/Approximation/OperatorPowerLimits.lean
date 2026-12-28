import HotSpots.Heat.Approximation.OperatorTelescoping

/-! Fixed-power convergence from telescoping, and a two-stage approximation limit. -/
noncomputable section
set_option autoImplicit false
open Set Filter Finset
open scoped Topology

namespace HotSpots.OperatorLimit

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}

theorem pow_strong_tendsto (A : ι → E →L[ℝ] E) (B : E →L[ℝ] E)
    (hA : ∀ i k, ‖A i ^ k‖ ≤ 1) (hlim : ∀ f, Tendsto (fun i => A i f) l (𝓝 (B f)))
    (N : ℕ) (f : E) : Tendsto (fun i => (A i ^ N) f) l (𝓝 ((B ^ N) f)) := by
  have hk (k : ℕ) : Tendsto
      (fun i => (A i ^ (N - 1 - k)) ((A i - B) ((B ^ k) f))) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => ‖A i ((B ^ k) f) - B ((B ^ k) f)‖)
    · apply Eventually.of_forall
      intro i
      exact ((A i ^ (N - 1 - k)).le_opNorm _).trans
        (by simpa only [one_mul, sub_apply] using
          mul_le_mul_of_nonneg_right (hA i (N - 1 - k)) (norm_nonneg ((A i - B) ((B ^ k) f))))
    · simpa only [sub_self, norm_zero] using ((hlim ((B ^ k) f)).sub_const (B ((B ^ k) f))).norm
  have hs : Tendsto (fun i => ∑ k ∈ range N,
      (A i ^ (N - 1 - k)) ((A i - B) ((B ^ k) f))) l (𝓝 0) := by
    simpa using tendsto_finsetSum (range N) (fun k _ => hk k)
  have he (i : ι) : (A i ^ N) f - (B ^ N) f = ∑ k ∈ range N,
      (A i ^ (N - 1 - k)) ((A i - B) ((B ^ k) f)) := by
    have h := congrArg (fun T : E →L[ℝ] E => T f) (pow_difference (A i) B N)
    simpa only [sub_apply, _root_.sum_apply,
      mul_apply_eq_comp] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_zero] using (hs.congr (fun i => (he i).symm)).norm

omit [NormedSpace ℝ E] in
/-- First take the varying-parameter limit at a fixed approximation order. -/
theorem tendsto_of_uniform_approximation [l.NeBot]
    (u : ι → E) (v : E) (a : ℕ → ι → E) (b : ℕ → E) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ N, ∀ᶠ i in l, ‖u i - a N i‖ ≤ e N)
    (hv : ∀ N, ‖b N - v‖ ≤ e N)
    (hab : ∀ N, Tendsto (a N) l (𝓝 (b N))) : Tendsto u l (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (he.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
  have ha := (hab N).eventually (Metric.ball_mem_nhds (b N) (show 0 < ε / 3 by positivity))
  filter_upwards [hu N, ha] with i hi hai
  have habi : ‖a N i - b N‖ < ε / 3 := by simpa only [Metric.mem_ball, dist_eq_norm] using hai
  have hb := hv N
  rw [dist_eq_norm]
  have htri := norm_add_le ((u i - a N i) + (a N i - b N)) (b N - v)
  have htri2 := norm_add_le (u i - a N i) (a N i - b N)
  have hid : (u i - a N i) + (a N i - b N) + (b N - v) = u i - v := by abel
  rw [hid] at htri
  linarith

end HotSpots.OperatorLimit
