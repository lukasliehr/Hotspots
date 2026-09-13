import HotSpots.Foundations.EmpiricalRadialResidual
import HotSpots.Foundations.BoundaryCutoffDeficit

/-! The complete pointwise residual estimate for the cutoff empirical OU extension. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Filter Metric Laplacian InnerProductSpace
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

theorem empirical_extension_time_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (he : ∀ x, |deriv (deriv f) x| ≤ E) {t : ℝ} (ht : 0 < t)
    (R : ℝ) (z : Space n) :
    deriv (fun s => extension R (EmpiricalOU.value f s) z) t =
      cutoff R z * deriv (fun s => EmpiricalOU.value f s (project R z)) t := by
  have hh := (EmpiricalOU.equation hf hC hD hE hb hd he ht (project R z)).const_mul (cutoff R z)
  rw [(EmpiricalOU.equation hf hC hD hE hb hd he ht (project R z)).deriv]
  exact hh.deriv

theorem empirical_extension_residual {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C D E M₁ M₂ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (he : ∀ x, |deriv (deriv f) x| ≤ E)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ s, |deriv profile s| ≤ M₁) (hb₂ : ∀ s, |deriv (deriv profile) s| ≤ M₂)
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) (z : Space n) (hz : ‖z‖ ≤ 2 * Real.sqrt n) :
    |deriv (fun s => extension (2 * Real.sqrt n) (EmpiricalOU.value f s) z) t -
      (Δ (extension (2 * Real.sqrt n) (EmpiricalOU.value f t))) z| ≤
      (20 * E + 10 * D + C * (M₁ + M₂)) * (1 + (2 * Real.sqrt n) ^ 2 - ‖z‖ ^ 2) / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  let R := 2 * Real.sqrt (n : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRn : R ^ 2 = 4 * (n : ℝ) := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hn'.le]; ring
  have hdef : 0 ≤ R ^ 2 - ‖z‖ ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr hz)
  have hfactor : 0 ≤ 1 + R ^ 2 - ‖z‖ ^ 2 := by linarith
  have hJ : 0 ≤ (1 + R ^ 2 - ‖z‖ ^ 2) / n := by positivity
  by_cases hz₀ : ‖z‖ < R / 4
  · have htime : (fun s => extension R (EmpiricalOU.value f s) z) = fun _ : ℝ => 0 := by
      funext s
      rw [extension, cutoff_zero hR hz₀.le, zero_mul]
    have hlap : (Δ (extension R (EmpiricalOU.value f t))) z = 0 := by
      rw [(laplacian_congr_nhds (extension_eventually_zero hR (EmpiricalOU.value f t) hz₀)).eq_of_nhds]
      simp
    change |deriv (fun s => extension R (EmpiricalOU.value f s) z) t -
      (Δ (extension R (EmpiricalOU.value f t))) z| ≤ _
    rw [htime, deriv_const, hlap, sub_self, abs_zero]
    positivity
  have hlow : R / 4 ≤ ‖z‖ := le_of_not_gt hz₀
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlow
  let u : Polar.UnitSphere n := ⟨normalize z, normalize_mem_sphere (norm_pos_iff.mp hzpos)⟩
  have heq : ‖z‖ • (u : Space n) = z := norm_smul_normalize z
  have hF := EmpiricalOU.spatial_contDiff (n := n) hf hC hD hE hb hd he t
  have hres := empirical_pullback_residual hf hC hD hE hb hd he hn ht hlow hz u
  rw [heq] at hres
  have hp : project R z = R • (u : Space n) := rfl
  have hlap := extension_laplacian hR hzpos hF u
  rw [heq] at hlap
  have hcut := cutoff_laplacian_deficit_bound hn hR hRn hM₁ hM₂ hb₁ hb₂ z hz
  have hval : |pullback R (EmpiricalOU.value f t) z| ≤ C :=
    EmpiricalOU.value_bound hf hC hD hE hb hd he t (project R z)
  have hc : |cutoff R z| ≤ 1 := by
    change |profile (‖z‖ / R)| ≤ 1
    rw [abs_of_nonneg (profile_bounds _).1]
    exact (profile_bounds _).2
  rw [empirical_extension_time_deriv hf hC hD hE hb hd he ht, hlap]
  have herr : cutoff R z * deriv (fun s => EmpiricalOU.value f s (project R z)) t -
      (cutoff R z * (Δ (pullback R (EmpiricalOU.value f t))) z +
        pullback R (EmpiricalOU.value f t) z * (Δ (cutoff R)) z) =
      cutoff R z * (deriv (fun s => EmpiricalOU.value f s (project R z)) t -
        (Δ (pullback R (EmpiricalOU.value f t))) z) -
      pullback R (EmpiricalOU.value f t) z * (Δ (cutoff R)) z := by ring
  rw [herr]
  calc
    _ ≤ |cutoff R z| * |deriv (fun s => EmpiricalOU.value f s (project R z)) t -
        (Δ (pullback R (EmpiricalOU.value f t))) z| +
        |pullback R (EmpiricalOU.value f t) z| * |(Δ (cutoff R)) z| := by
      simpa only [abs_mul] using abs_sub
        (cutoff R z * (deriv (fun s => EmpiricalOU.value f s (project R z)) t -
          (Δ (pullback R (EmpiricalOU.value f t))) z))
        (pullback R (EmpiricalOU.value f t) z * (Δ (cutoff R)) z)
    _ ≤ 1 * ((20 * E + 10 * D) * (1 + R ^ 2 - ‖z‖ ^ 2) / n) +
        C * ((M₁ + M₂) * (1 + R ^ 2 - ‖z‖ ^ 2) / n) :=
      add_le_add (mul_le_mul hc (by simpa only [hp] using hres) (abs_nonneg _) (by norm_num))
        (mul_le_mul hval hcut (abs_nonneg _) hC)
    _ = _ := by ring

end HotSpots.RadialProjection
