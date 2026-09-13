import HotSpots.Foundations.WingHeatRates
import HotSpots.Foundations.WingClippedCoreProfile
import HotSpots.Foundations.CoreTransverseData

/-! Every actual clipped profile family has the asserted hot-point heat limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeakTransport WeightedSobolev CoreCold
local instance limitWingCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) := wingHeatCompact n m
local instance limitWingFinite (n : ℕ) (m : ℝ) : IsFiniteMeasure (volume.restrict (domain n m)) := wingHeatFinite n m
local instance limitBallCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) := wingBallCompact n R
local instance limitBallFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) := wingBallFinite n R

theorem interior_profile_heat_tendsto {n : ℕ} (hn : 0 < n) {D b β c : ℝ} {Q : ℝ≥0}
    {ψ : ℝ → ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b)
    (u : NormalizedCore hD hψ hb β hn) (hc : 0 ≤ c)
    (hq : LipschitzOnWith Q (fun y => u.value (point n (4, y))) (closedBall 0 (2 * Real.sqrt n)))
    (ell : ℕ → ℝ) (hell : ∀ j, 1 ≤ ell j) (hlim : Tendsto ell atTop atTop)
    (F : ℕ → Space (n + 1) → ℝ) (hF : ∀ j, ClippedCoreProfile (ell j) c Q u.value (F j))
    (t : ℝ≥0) :
    Tendsto (fun j => heat hn (lt_of_lt_of_le zero_lt_one (hell j)) t
      (continuousRestriction (closure (domain n (ell j))) (F j))
      ⟨hotPoint n (ell j), hotPoint_mem hn (hell j)⟩) atTop
      (𝓝 (OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t
        (CoreTransverse.face hD hψ hb β hn u) ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (interior_error_tendsto n c Q (t : ℝ)).comp hlim
  apply squeeze_zero (fun _ => norm_nonneg _) _ he
  intro j
  have hm : 0 < ell j := lt_of_lt_of_le zero_lt_one (hell j)
  let φ := continuousRestriction (closure (domain n (ell j))) (F j)
  let q := CoreTransverse.face hD hψ hb β hn u
  have hrep : ∀ x, φ x = F j x.val := continuousRestriction_apply (hF j).continuous
  have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => (hrep x).symm ▸ (hF j).bounded x.val x.property
  have hq1 : ∀ x, |q x| ≤ 1 := by
    intro x
    have hx := CoreTransverse.face_bounds hD hψ hb β hn u x
    exact abs_le.mpr ⟨by linarith only [hx.1], hx.2⟩
  have hε : 0 ≤ clippingError n c Q (ell j) := by unfold clippingError; positivity
  have hh := interior_heat_bound hn hm (hell j) hc hε φ q hrep (fun _ => rfl) hq hφ1 hq1 (hF j).approximation t
  simpa only [Real.norm_eq_abs, clippingError, Function.comp_apply, φ, q] using hh

end HotSpots.Wing
