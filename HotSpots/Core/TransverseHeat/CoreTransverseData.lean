import HotSpots.Core.Normalization.AnalyticCoreNormalization
import HotSpots.Core.ColdBound.AnalyticColdRealization
import HotSpots.Core.Statistics.VectorClipping

/-! The actual core face and fiber maximum as continuous transverse data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreTransverse
open Cylinder WeightedSobolev CoreCold

theorem point_transverse_dist {n : ℕ} (x : ℝ) (y z : Space n) :
    dist (point n (x, y)) (point n (x, z)) = dist y z := by
  rw [dist_eq_norm, ← map_sub]
  simp only [Prod.mk_sub_mk, sub_self]
  have he := norm_sq_split n (point n (0, y - z))
  simp only [coordinate_point, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at he
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (point n (0, y - z)), norm_nonneg (y - z)]

variable {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
  (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)

theorem face_continuous : ContinuousOn (fun y => u.value (point n (4, y))) (closure (GaussianBall.ouDomain n)) :=
  u.continuous.comp ((point n).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun y hy => point_mem_closure IntervalBaseline.length_pos (by norm_num) hy)

def face : C(closure (GaussianBall.ouDomain n), ℝ) :=
  closureOfRepresentative (fun y => u.value (point n (4, y))) (face_continuous hD hψ hb β hn u)

theorem face_bounds (y : closure (GaussianBall.ouDomain n)) : face hD hψ hb β hn u y ∈ Icc (0 : ℝ) 1 :=
  normalizedCore_bounds hD hψ hb β hn u _ (point_mem_closure IntervalBaseline.length_pos (by norm_num) y.2)

theorem maximum_bounds {y : Space n} (hy : y ∈ closure (GaussianBall.ouDomain n)) :
    fiberSup 4 u.value y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨x, hx, he⟩ := fiberSup_attained IntervalBaseline.length_pos u.continuous hy
  rw [← he]
  exact ⟨abs_nonneg _, by
    have hh := normalizedCore_bounds hD hψ hb β hn u _ (point_mem_closure IntervalBaseline.length_pos hx hy)
    rw [abs_of_nonneg hh.1]
    exact hh.2⟩

variable {L : ℝ≥0} (hL : LipschitzOnWith L u.value (closure (domain 4 (GaussianBall.ouDomain n))))

include hL

theorem face_lipschitz : LipschitzWith L (face hD hψ hb β hn u) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  change dist (u.value (point n (4, y))) (u.value (point n (4, z))) ≤ (L : ℝ) * dist y.val z.val
  have hh := hL.dist_le_mul (point n (4, y)) (point_mem_closure IntervalBaseline.length_pos (by norm_num) y.2)
    (point n (4, z)) (point_mem_closure IntervalBaseline.length_pos (by norm_num) z.2)
  rw [point_transverse_dist] at hh
  exact hh

theorem maximum_lipschitz : LipschitzOnWith L (fiberSup 4 u.value) (closure (GaussianBall.ouDomain n)) := by
  apply fiberSup_lipschitz IntervalBaseline.length_pos u.continuous
  intro x hx y hy z hz
  simpa only [point_transverse_dist, Real.dist_eq] using hL.dist_le_mul _ (point_mem_closure IntervalBaseline.length_pos hx hy)
    _ (point_mem_closure IntervalBaseline.length_pos hx hz)

def maximum : C(closure (GaussianBall.ouDomain n), ℝ) :=
  closureOfRepresentative (fiberSup 4 u.value) (maximum_lipschitz hD hψ hb β hn u hL).continuousOn

omit hL in
theorem maximum_cold {c d : ℝ}
    (hcold : ∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      cold ψ c d y → u.value (point n (x, y)) < 1 / 10)
    {y : Space n} (hy : y ∈ closure (GaussianBall.ouDomain n)) (hyc : cold ψ c d y) :
    fiberSup 4 u.value y < 1 / 10 := by
  obtain ⟨x, hx, he⟩ := fiberSup_attained IntervalBaseline.length_pos u.continuous hy
  rw [← he, abs_of_nonneg (normalizedCore_bounds hD hψ hb β hn u _ (point_mem_closure IntervalBaseline.length_pos hx hy)).1]
  apply hcold x hx y _ hyc
  have he : closure (GaussianBall.ouDomain n) = closedBall (0 : Space n) (2 * Real.sqrt n) :=
    closure_ball 0 (GaussianBall.radius_pos hn).ne'
  exact he ▸ hy

end HotSpots.CoreTransverse

namespace HotSpots.Clipping

def closureMap {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    C(closure (GaussianBall.ouDomain n), closure (GaussianBall.ouDomain n)) where
  toFun y := ⟨vector a y, by
    have he : closure (GaussianBall.ouDomain n) = closedBall (0 : Space n) (2 * Real.sqrt n) :=
      closure_ball 0 (GaussianBall.radius_pos hn).ne'
    exact he.symm.subset (preserves_closedBall ha (he.subset y.2))⟩
  continuous_toFun := ((vector_lipschitz ha).continuous.comp continuous_subtype_val).subtype_mk _

def onClosure {n : ℕ} (hn : 0 < n) (f : C(closure (GaussianBall.ouDomain n), ℝ))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : C(closure (GaussianBall.ouDomain n), ℝ) :=
  f.comp (closureMap hn ha)

end HotSpots.Clipping
