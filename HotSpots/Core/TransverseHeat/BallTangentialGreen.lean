import HotSpots.Core.TransverseHeat.BallInteriorCutoff
import HotSpots.Sobolev.Calculus.WeightedLocalGreen
import HotSpots.Heat.Comparison.BallHeatVariance
import HotSpots.Barrel.OuterTrace.BarrelRadialFunction

/-! The full weak Neumann identity for smooth functions constant along outer rays. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric Laplacian
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
variable {n : ℕ} {R : ℝ}

theorem interiorCutoff_integral_tendsto (hR : 0 < R) {g : Space n → ℝ}
    (hg : Integrable g (volume.restrict (ball (0 : Space n) R))) :
    Tendsto (fun k : ℕ => ∫ z in ball (0 : Space n) R, interiorCutoff R k z * g z)
      atTop (𝓝 (∫ z in ball (0 : Space n) R, g z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
  · intro k
    exact (interiorCutoff_contDiff R k).continuous.aestronglyMeasurable.mul hg.1
  · exact hg.norm
  · intro k
    filter_upwards [] with z
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (interiorCutoff_bounds R k z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (interiorCutoff_bounds R k z).2
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    simpa only [one_mul] using
      (interiorCutoff_tendsto_one hR (mem_ball_zero_iff.mp hz)).mul_const (g z)

theorem tangential_green (hR : 0 < R) (hbig : 4 ≤ R ^ 2)
    {F u : Space n → ℝ} {G : Space n → Space n}
    (hF : ContDiff ℝ 2 F)
    (hflux : ∀ z, R / 2 < ‖z‖ → inner ℝ z (gradient F z) = 0)
    (hu : HasH1Gradient (ball (0 : Space n) R) u G) :
    (∫ z in ball (0 : Space n) R, inner ℝ (gradient F z) (G z)) =
      ∫ z in ball (0 : Space n) R, -(Δ F) z * u z := by
  let B := ball (0 : Space n) R
  letI : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa [B] using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩
  have hgrad : MemLp (gradient F) 2 (volume.restrict B) :=
    bounded_continuous_memLp isOpen_ball isBounded_ball
      (continuous_gradient (hF.of_le (by norm_num))).continuousOn
  have hlap : MemLp (Δ F) 2 (volume.restrict B) :=
    bounded_continuous_memLp isOpen_ball isBounded_ball (Barrel.ambient_laplacian_continuous hF).continuousOn
  have hA : Integrable (fun z => inner ℝ (gradient F z) (G z)) (volume.restrict B) :=
    (hgrad.norm.integrable_mul hu.2.1.norm).mono'
      (hgrad.1.inner (𝕜 := ℝ) hu.2.1.1)
      (Eventually.of_forall fun z => norm_inner_le_norm (gradient F z) (G z))
  have hB := hlap.neg.integrable_mul hu.1
  have hEq (k : ℕ) :
      (∫ z in B, interiorCutoff R k z * inner ℝ (gradient F z) (G z)) =
        ∫ z in B, interiorCutoff R k z * (-(Δ F) z * u z) := by
    have hs := interiorCutoff_contDiff (n := n) R k
    obtain ⟨M, hM⟩ := (compactSupport_gradient (interiorCutoff_compactSupport (n := n) hR k)).exists_bound_of_continuous
      (continuous_gradient (hs.of_le (by simp)))
    have hm := hu.smooth_mul hs
      (C := 1) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (interiorCutoff_bounds R k z).1]
        exact (interiorCutoff_bounds R k z).2)
      (Eventually.of_forall hM)
    have hh := compact_weighted_green (OrdinaryBallHeat.domain_isBoundedConvex hR)
      (show HasH1Gradient B (fun _ => 1) (fun _ => -(1 : ℝ) • (0 : Space n)) from
        by simpa using hasH1Gradient_const B 1)
      hF (interiorSet_compact hR k) (interiorSet_subset_ball hR k) hm
      (Eventually.of_forall fun z hz => by
        have hz0 : interiorCutoff R k z = 0 := by
          by_contra hne
          exact hz (interiorCutoff_support R k (subset_closure hne))
        simp only [hz0, zero_mul])
    have horth (z : Space n) : inner ℝ (gradient F z) (gradient (interiorCutoff R k) z) = 0 := by
      rw [real_inner_comm]
      exact interiorCutoff_gradient_orthogonal hR hbig hflux k z
    simpa only [inner_zero_left, add_zero, neg_smul, one_smul,
      zero_smul, neg_zero, one_mul, inner_add_right, real_inner_smul_right,
      horth, mul_zero, mul_left_comm] using hh
  exact tendsto_nhds_unique (interiorCutoff_integral_tendsto hR hA)
    ((interiorCutoff_integral_tendsto hR hB).congr (fun k => (hEq k).symm))

end HotSpots.RadialProjection
