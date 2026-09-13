import HotSpots.Foundations.CoreColdTailBounds
import HotSpots.Foundations.CylinderQuadraticDriftBarrier

/-! The cold estimate for every actual bounded mixed eigenfunction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreCold
open Cylinder WeightedSobolev CoreParameter

def drift (L : ℝ≥0) (c d : ℝ) : ℝ := 80 * (84 * coefficient L c d + 3)

theorem drift_gt_two (L : ℝ≥0) (c d : ℝ) : 2 < drift L c d := by
  unfold drift
  nlinarith [coefficient_nonneg L c d]

theorem pointwise_cold_bound {n : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β c d b D : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hd : 0 < d) (hb : drift (detectorFirst ψ) c d ≤ b)
    (hD : 0 ≤ D) (hn : 0 < n)
    (hL : LipschitzOnWith ⟨5 * Real.sqrt n, by positivity⟩
      (halfPotential (n := n) (D / n) (parameter (n := n) ψ β d b))
        (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))))
    (W : Weight (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))))
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain 4 (ball 0 (2 * Real.sqrt n)))]
      ConditionalKernel.jointDensity (D / n) (parameter ψ β d b))
    {ev : ℝ} (hev : ev ∈ Icc 0 2)
    (u : mixedSpace (by norm_num : (0 : ℝ) < 4) isOpen_ball isBounded_ball
      (convex_ball _ _) (nonempty_ball.mpr (by positivity : 0 < 2 * Real.sqrt (n : ℝ))) W)
    (hu : ∀ v : mixedSpace (by norm_num : (0 : ℝ) < 4) isOpen_ball isBounded_ball
      (convex_ball _ _) (nonempty_ball.mpr (by positivity : 0 < 2 * Real.sqrt (n : ℝ))) W,
      energy W u.val v.val = ev * inner ℝ (scalarMap W u.val) (scalarMap W v.val))
    {f : Space (n + 1) → ℝ} (hf : ContinuousOn f (closure (domain 4 (ball 0 (2 * Real.sqrt n)))))
    (hrep : scalarMap W u.val =ᵐ[W.measure] f) (hub : ∀ᵐ z ∂W.measure, f z ≤ 1)
    {x : ℝ} (hx : x ∈ Icc 0 4) {y : Space n} (hy : y ∈ closedBall 0 (2 * Real.sqrt n))
    (hyc : cold ψ c d y) : f (point n (x, y)) ≤ 1 / 20 := by
  have hb2 : 2 ≤ b := (drift_gt_two (detectorFirst ψ) c d).le.trans hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : 0 < 2 * Real.sqrt (n : ℝ) := by positivity
  let C := coefficient (detectorFirst ψ) c d
  let p := point n (x, y)
  have hp : p ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))) := by
    apply point_mem_closure (by norm_num) hx
    rwa [closure_ball 0 hR.ne']
  have hU : ∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
      (W.density z : ℝ) = Real.exp (-halfPotential (D / n) (parameter ψ β d b) z) :=
    hw.mono fun z hz => hz.trans (halfPotential_density _ _ z)
  have hsize : (2 : ℝ) + 1 + C / n *
      (2 * (n + 1 : ℕ) + 2 * (5 * Real.sqrt n) * (8 * Real.sqrt n)) ≤ (1 / 80 : ℝ) * b := by
    have hm := quadratic_moment_coefficient hn (coefficient_nonneg (detectorFirst ψ) c d)
    change 80 * (84 * C + 3) ≤ b at hb
    change C / n * _ ≤ 84 * C at hm
    linarith
  have hbound := mixed_eigen_quadratic_barrier (by norm_num : (0 : ℝ) < 4)
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W
    (CoreParameter.contDiff (hψ.of_le (by simp)) β d b).continuous.aemeasurable
    (fun z _ => mem_Icc ψ β d hb2 z) (div_nonneg hD hnR.le) hw hL hU
    (fun z hz w hw => halfCore_diameter_scaled hn hz hw) hp
    (by norm_num : (0 : ℝ) ≤ 1 / 80) (div_nonneg (coefficient_nonneg _ _ _) hnR.le)
    hev.1 hev.2 hsize (by
      intro z hz hq
      by_contra hne
      have hp' : transverse n p ∈ closedBall 0 (2 * Real.sqrt n) := by
        change ((coordinate n) (point n (x, y))).2 ∈ closedBall 0 (2 * Real.sqrt n)
        simpa only [coordinate_point] using hy
      have hpc : cold ψ c d (transverse n p) := by
        change cold ψ c d ((coordinate n) (point n (x, y))).2
        simpa only [coordinate_point] using hyc
      have hgap := ambient_quadratic_gap (hψ.of_le (by simp))
        (supremum_bounds hψ hcompact β d).1 hn hβ hc hd hp'
        (ball_subset_closedBall hz.2) hpc hne
      exact (not_lt_of_ge hgap) hq) u hu (by
      filter_upwards [hrep, hub] with z hz hbz
      rwa [hz])
  have hbarcont : Continuous (fun z => (1 / 80 : ℝ) * axial n z + C / n * ‖z - p‖ ^ 2) := by fun_prop
  have hAe : ∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
      f z ≤ (1 / 80 : ℝ) * axial n z + C / n * ‖z - p‖ ^ 2 := by
    apply W.ae_iff.mp
    filter_upwards [hbound, hrep] with z hz hr
    rwa [hr] at hz
  have hh := StatementAudit.closure_le_of_ae (domain_open isOpen_ball) hf hbarcont.continuousOn hAe p hp
  have hax : axial n p = x := by simp only [p, axial_apply, point_head]
  rw [hax, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hh
  change f (point n (x, y)) ≤ _ at hh
  linarith [hx.2]

end HotSpots.CoreCold
