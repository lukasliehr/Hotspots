import HotSpots.Foundations.WingHeatGeometry

/-! Euclidean heat neighborhoods project into the required axial wing windows. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace HotSpots.Wing
open Cylinder WeakTransport

theorem axial_point {n : ℕ} (a : ℝ) (y : Space n) : axial n (point n (a, y)) = a := by
  change (coordinate n (point n (a, y))).1 = a
  rw [coordinate_point]

theorem transverse_point {n : ℕ} (a : ℝ) (y : Space n) : transverse n (point n (a, y)) = y := by
  change (coordinate n (point n (a, y))).2 = y
  rw [coordinate_point]

theorem axial_dist_le {n : ℕ} (x y : Space (n + 1)) : dist (axial n x) (axial n y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact axial_norm_le n (x - y)

def hotPoint (n : ℕ) (m : ℝ) : Space (n + 1) := point n (4 + Real.sqrt m, 0)

theorem hotPoint_mem {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 1 ≤ m) : hotPoint n m ∈ closure (domain n m) := by
  have hm0 : 0 < m := by linarith
  apply slab_point_mem_closure (by linarith [length_pos hm0] : -4 - length m < 4 + length m)
  · exact ⟨by linarith [length_pos hm0, Real.sqrt_nonneg m], by linarith [length_ge_sqrt hm]⟩
  · exact subset_closure (mem_ball_self (CoreMarginal.radius_pos hn))

theorem hot_window {n : ℕ} {m : ℝ} (hm : 0 < m) {x : Space (n + 1)}
    (hx : x ∈ closure (domain n m)) (hnear : dist x (hotPoint n m) ≤ Real.sqrt m / 2) :
    axial n x - 4 ∈ Icc 0 (length m) ∧ characteristicTime m (axial n x - 4) ≤ 2 / m := by
  have ha := (axial_dist_le x (hotPoint n m)).trans hnear
  rw [hotPoint, axial_point, Real.dist_eq] at ha
  have he : axial n x - (4 + Real.sqrt m) = (axial n x - 4) - Real.sqrt m := by ring
  rw [he] at ha
  have ht := interior_time_bound hm ha
  have hcoord := closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hx
  have hmax : axial n x ≤ 4 + length m := hcoord.1.2
  exact ⟨⟨ht.1, by linarith⟩, ht.2⟩

theorem terminal_window_right {n : ℕ} {m : ℝ} (hm : 1 ≤ m) {x : Space (n + 1)} {y : Space n}
    (hx : x ∈ closure (domain n m)) (hnear : dist x (point n (4 + length m, y)) ≤ Real.sqrt m) :
    axial n x - 4 ∈ Icc 0 (length m) ∧ |characteristicTime m (axial n x - 4) - 1| ≤ 2 / Real.sqrt m := by
  have hm0 : 0 < m := by linarith
  have ha := (axial_dist_le x (point n (4 + length m, y))).trans hnear
  rw [axial_point, Real.dist_eq] at ha
  have hcoord := closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hx
  have hmax : axial n x ≤ 4 + length m := hcoord.1.2
  have hh := (abs_le.mp ha).1
  have hz : axial n x - 4 ∈ Icc 0 (length m) :=
    ⟨by linarith [length_ge_sqrt hm], by linarith⟩
  exact ⟨hz, terminal_time_bound hm0 hz (by linarith)⟩

theorem terminal_window_left {n : ℕ} {m : ℝ} (hm : 1 ≤ m) {x : Space (n + 1)} {y : Space n}
    (hx : x ∈ closure (domain n m)) (hnear : dist x (point n (-4 - length m, y)) ≤ Real.sqrt m) :
    -axial n x - 4 ∈ Icc 0 (length m) ∧ |characteristicTime m (-axial n x - 4) - 1| ≤ 2 / Real.sqrt m := by
  have hm0 : 0 < m := by linarith
  have ha := (axial_dist_le x (point n (-4 - length m, y))).trans hnear
  rw [axial_point, Real.dist_eq] at ha
  have hcoord := closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hx
  have hmin : -4 - length m ≤ axial n x := hcoord.1.1
  have hh := (abs_le.mp ha).2
  have hz : -axial n x - 4 ∈ Icc 0 (length m) :=
    ⟨by linarith [length_ge_sqrt hm], by linarith⟩
  exact ⟨hz, terminal_time_bound hm0 hz (by linarith)⟩

end HotSpots.Wing
