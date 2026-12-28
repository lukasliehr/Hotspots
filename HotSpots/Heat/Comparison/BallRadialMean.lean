import HotSpots.Heat.Comparison.BallHeatVariance
import HotSpots.Heat.Comparison.NeumannContinuousMass
import HotSpots.UpperBound.VolumeInertiaBound

/-! The exact ball mean and its transfer through ordinary heat. The final
lemma isolates the remaining radial maximum assertion needed for the sharp
boundary deficit estimate; it does not assume that assertion as a theorem. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Topology NNReal

namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}

def normSquare : C(closure (ball (0 : Space n) R), ℝ) :=
  ⟨fun x => ‖x.1‖ ^ 2, continuous_subtype_val.norm.pow 2⟩

theorem ball_volume_real (hR : 0 < R) :
    volume.real (ball (0 : Space n) R) = Polar.unitBallVolume n * R ^ n := by
  change (Polar.ballMass n R).toReal = _
  rw [Polar.ballMass_eq n hR, ENNReal.toReal_ofReal (Polar.ballMassReal_pos n hR).le]
  rfl

theorem normSquare_integral (hn : 0 < n) (hR : 0 < R) :
    (∫ x in ball (0 : Space n) R, closureExtend (normSquare (n := n) (R := R)) x) =
      volume.real (ball (0 : Space n) R) * ((n : ℝ) * R ^ 2 / (n + 2)) := by
  have he : (∫ x in ball (0 : Space n) R, closureExtend (normSquare (n := n) (R := R)) x) =
      ∫ x in ball (0 : Space n) R, ‖x‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    rw [closureExtend_apply _ (subset_closure hx)]
    rfl
  rw [he, VolumeInertia.origin_ball_inertia hn hR, ball_volume_real hR, pow_add]
  ring

variable [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]

theorem heat_integral (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0)
    (f : C(closure (ball (0 : Space n) R), ℝ)) :
    (∫ x in ball (0 : Space n) R, closureExtend (heat hn hR t f) x) =
      ∫ x in ball (0 : Space n) R, closureExtend f x := by
  have h := continuousNeumannHeat_integral (OrdinaryNeumann.weight (ball (0 : Space n) R)) hn
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (OrdinaryNeumann.zero_lipschitz _) (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR))
    (OrdinaryNeumann.zero_density _) t f
  simpa only [heat, OrdinaryNeumann.weight, BoundedWeight.one_measure] using h

theorem heat_normSquare_integral (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) :
    (∫ x in ball (0 : Space n) R, closureExtend (heat hn hR t normSquare) x) =
      volume.real (ball (0 : Space n) R) * ((n : ℝ) * R ^ 2 / (n + 2)) := by
  rw [heat_integral hn hR, normSquare_integral hn hR]

theorem radial_deficit_of_maximum (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0)
    (x : closure (ball (0 : Space n) R))
    (hmax : ∀ y : closure (ball (0 : Space n) R),
      heat hn hR t normSquare y ≤ heat hn hR t normSquare x) :
    heat hn hR t (ContinuousMap.const _ (R ^ 2) - normSquare) x ≤ 2 * R ^ 2 / (n + 2) := by
  have hi : IntegrableOn (closureExtend (heat hn hR t normSquare)) (ball (0 : Space n) R) volume :=
    (bounded_continuous_memLp isOpen_ball isBounded_ball (closureExtend_continuousOn _)).integrable
      (by norm_num)
  have hupper : (∫ y in ball (0 : Space n) R, closureExtend (heat hn hR t normSquare) y) ≤
      volume.real (ball (0 : Space n) R) * heat hn hR t normSquare x := by
    calc
      _ ≤ ∫ _y in ball (0 : Space n) R, heat hn hR t normSquare x := by
        apply setIntegral_mono_on hi (integrable_const _) measurableSet_ball
        intro y hy
        rw [closureExtend_apply _ (subset_closure hy)]
        exact hmax ⟨y, subset_closure hy⟩
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  rw [heat_normSquare_integral hn hR] at hupper
  have hvol : 0 < volume.real (ball (0 : Space n) R) := by
    rw [ball_volume_real hR]
    exact mul_pos (Polar.unitBallVolume_pos n) (pow_pos hR _)
  have havg := le_of_mul_le_mul_left hupper hvol
  have hconst : heat hn hR t (ContinuousMap.const _ (R ^ 2)) = ContinuousMap.const _ (R ^ 2) :=
    continuousNeumannHeat_const (OrdinaryNeumann.weight (ball (0 : Space n) R)) hn
      isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
      (OrdinaryNeumann.zero_lipschitz _) (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR))
      (OrdinaryNeumann.zero_density _) t (R ^ 2)
  rw [map_sub, hconst, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  have hden : (0 : ℝ) < n + 2 := by positivity
  have hid : R ^ 2 - (n : ℝ) * R ^ 2 / (n + 2) = 2 * R ^ 2 / (n + 2) := by
    field_simp
    ring
  linarith

theorem scaled_radial_deficit_le_eight (n : ℕ) :
    2 * (2 * Real.sqrt (n : ℝ)) ^ 2 / (n + 2) ≤ 8 := by
  have hden : (0 : ℝ) < n + 2 := by positivity
  apply (div_le_iff₀ hden).mpr
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]

end HotSpots.OrdinaryBallHeat
