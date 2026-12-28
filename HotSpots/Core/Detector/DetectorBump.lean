import HotSpots.Core.Statistics.GaussianStatisticConcentration
import HotSpots.Core.Statistics.GaussianExcessMean
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! An actual normalized smooth bump strictly inside (0,a), and its reflected detector. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped ContDiff

namespace HotSpots.Detector

def bump (a : ℝ) (ha : 0 < a) : ContDiffBump (a / 2) where
  rIn := a / 8
  rOut := a / 4
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def omega (a : ℝ) (ha : 0 < a) : ℝ → ℝ := (bump a ha).normed volume

theorem omega_contDiff (a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (omega a ha) :=
  (bump a ha).contDiff_normed

theorem omega_nonneg (a : ℝ) (ha : 0 < a) (x : ℝ) : 0 ≤ omega a ha x :=
  (bump a ha).nonneg_normed x

theorem omega_integrable (a : ℝ) (ha : 0 < a) : Integrable (omega a ha) volume :=
  (bump a ha).integrable_normed

theorem omega_integral (a : ℝ) (ha : 0 < a) : (∫ x, omega a ha x) = 1 :=
  (bump a ha).integral_normed

theorem omega_compactSupport (a : ℝ) (ha : 0 < a) : HasCompactSupport (omega a ha) :=
  (bump a ha).hasCompactSupport_normed

theorem omega_tsupport (a : ℝ) (ha : 0 < a) :
    tsupport (omega a ha) ⊆ Icc (a / 4) (3 * a / 4) := by
  intro x hx
  have h : x ∈ closedBall (a / 2) (a / 4) := by
    change x ∈ tsupport ((bump a ha).normed (volume : Measure ℝ)) at hx
    rw [(bump a ha).tsupport_normed_eq] at hx
    exact hx
  have habs : |x - a / 2| ≤ a / 4 := by simpa only [mem_closedBall, Real.dist_eq] using h
  have hbounds := abs_le.mp habs
  constructor <;> linarith

theorem omega_tsupport_open (a : ℝ) (ha : 0 < a) : tsupport (omega a ha) ⊆ Ioo (0 : ℝ) a := by
  intro x hx
  have h := omega_tsupport a ha hx
  constructor <;> linarith [h.1, h.2]

theorem omega_zero_of_nonpos (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : x ≤ 0) : omega a ha x = 0 := by
  by_contra hn
  have h := omega_tsupport_open a ha (subset_tsupport _ (show x ∈ Function.support (omega a ha) from hn))
  linarith [h.1]

theorem omega_pos_center (a : ℝ) (ha : 0 < a) : 0 < omega a ha (a / 2) := by
  have hn : omega a ha (a / 2) ≠ 0 := by
    change a / 2 ∈ Function.support ((bump a ha).normed volume)
    rw [(bump a ha).support_normed_eq]
    exact mem_ball_self (by change 0 < a / 4; positivity)
  exact lt_of_le_of_ne (omega_nonneg a ha _) (Ne.symm hn)

def antisymmetric (w : ℝ → ℝ) (r : ℝ) : ℝ := w (r - 1) - w (1 - r)

theorem antisymmetric_contDiff {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (antisymmetric w) := by
  unfold antisymmetric
  fun_prop

theorem antisymmetric_tsupport {w : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hs : tsupport w ⊆ Icc (a / 4) (3 * a / 4)) :
    tsupport (antisymmetric w) ⊆ Icc (1 - 3 * a / 4) (1 + 3 * a / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  have hne : w (r - 1) ≠ 0 ∨ w (1 - r) ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (by simp only [antisymmetric, h.1, h.2, sub_self])
  rcases hne with hne | hne
  · have h := hs (subset_tsupport _ hne)
    constructor <;> linarith [h.1, h.2]
  · have h := hs (subset_tsupport _ hne)
    constructor <;> linarith [h.1, h.2]

theorem antisymmetric_compactSupport {w : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hs : tsupport w ⊆ Icc (a / 4) (3 * a / 4)) : HasCompactSupport (antisymmetric w) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (antisymmetric_tsupport ha hs)

theorem antisymmetric_tsupport_open {w : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hs : tsupport w ⊆ Icc (a / 4) (3 * a / 4)) :
    tsupport (antisymmetric w) ⊆ Ioo (1 - a) (1 + a) := by
  intro r hr
  have h := antisymmetric_tsupport ha hs hr
  constructor <;> linarith [h.1, h.2]

theorem detector_nonzero (a : ℝ) (ha : 0 < a) : antisymmetric (omega a ha) ≠ 0 := by
  intro h
  have hz : antisymmetric (omega a ha) (1 + a / 2) = 0 := congrFun h _
  have hp := omega_pos_center a ha
  have he : 1 - (1 + a / 2) = -a / 2 := by ring
  simp only [antisymmetric, add_sub_cancel_left, he,
    omega_zero_of_nonpos a ha (by linarith : -a / 2 ≤ 0), sub_zero] at hz
  linarith

end HotSpots.Detector
