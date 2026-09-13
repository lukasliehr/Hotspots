import HotSpots.Foundations.WingLocalizationGeometry
import HotSpots.Foundations.WingProfileEnvelope

/-! The actual clipping approximation is uniformly hot near the interior start and cold near both ends. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric
open scoped NNReal
namespace HotSpots.Wing
open Cylinder WeakTransport
variable {n : ℕ} {m c ε : ℝ} {Q : ℝ≥0} {q : Space n → ℝ} {F : Space (n + 1) → ℝ}
  (hm : 0 < m) (hc : 0 ≤ c)
  (hq : LipschitzOnWith Q q (closedBall (0 : Space n) (2 * Real.sqrt n)))
  (happrox : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
    |F (point n (4 + z, y)) - q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| ≤ ε ∧
    abs (|F (point n (-4 - z, y))| - |q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)|) ≤ ε)

include hc hq happrox

theorem hot_profile_bound {z : ℝ} (hz : z ∈ Icc 0 (length m))
    (hτ : characteristicTime m z ≤ 2 / m) {y : Space n}
    (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
    |F (point n (4 + z, y)) - q y| ≤ ε + 4 * Q * c * (2 * Real.sqrt n) / m := by
  have hd := clipped_trace_time_bound hc hq (characteristicTime_nonneg m z) (le_refl (0 : ℝ)) hy
  have hzero : Clipping.vector (Real.exp (-2 * c * 0)) y = y := by
    ext i
    simp [Clipping.vector_apply, Clipping.scalar]
  rw [hzero, sub_zero, abs_of_nonneg (characteristicTime_nonneg m z)] at hd
  have hC : 0 ≤ (Q : ℝ) * (2 * c * (2 * Real.sqrt n)) := by positivity
  have he : (Q : ℝ) * (2 * c * (2 * Real.sqrt n)) * (2 / m) =
      4 * Q * c * (2 * Real.sqrt n) / m := by ring
  have hder := hd.trans ((mul_le_mul_of_nonneg_left hτ hC).trans_eq he)
  have hh := (happrox z hz y hy).1
  exact (abs_sub_le _ (q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)) _).trans
    (add_le_add hh hder)

include hm in
theorem hot_local_bound {x : Space (n + 1)} (hx : x ∈ closure (domain n m))
    (hnear : dist x (hotPoint n m) ≤ Real.sqrt m / 2) :
    |F x - q (transverse n x)| ≤ ε + 4 * Q * c * (2 * Real.sqrt n) / m := by
  obtain ⟨hz, ht⟩ := hot_window hm hx hnear
  have hy : transverse n x ∈ closedBall (0 : Space n) (2 * Real.sqrt n) :=
    (closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hx).2
  have h := hot_profile_bound hc hq happrox hz ht hy
  have he : point n (4 + (axial n x - 4), transverse n x) = x := by
    rw [add_sub_cancel]
    exact point_coordinate n x
  rwa [he] at h

theorem terminal_profile_bound
    (hterminal : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |q (Clipping.vector (Real.exp (-2 * c)) y)| ≤ 1 / 10)
    {z : ℝ} (hz : z ∈ Icc 0 (length m))
    (hτ : |characteristicTime m z - 1| ≤ 2 / Real.sqrt m) {y : Space n}
    (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
    |F (point n (4 + z, y))| ≤ 1 / 10 + ε + 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m ∧
    |F (point n (-4 - z, y))| ≤ 1 / 10 + ε + 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m := by
  have hd := clipped_trace_time_bound hc hq (characteristicTime_nonneg m z) (by norm_num : (0 : ℝ) ≤ 1) hy
  simp only [mul_one] at hd
  have hC : 0 ≤ (Q : ℝ) * (2 * c * (2 * Real.sqrt n)) := by positivity
  have he : (Q : ℝ) * (2 * c * (2 * Real.sqrt n)) * (2 / Real.sqrt m) =
      4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m := by ring
  have hder := hd.trans ((mul_le_mul_of_nonneg_left hτ hC).trans_eq he)
  have hqbound := abs_le_sub_add (q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))
    (q (Clipping.vector (Real.exp (-2 * c)) y))
  have ht := hterminal y hy
  have hpos := abs_le_sub_add (F (point n (4 + z, y)))
    (q (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))
  have hp := (happrox z hz y hy).1
  have hn := (abs_le.mp (happrox z hz y hy).2).2
  constructor <;> linarith only [hder, hqbound, ht, hpos, hp, hn]

theorem terminal_local_right {x : Space (n + 1)} {y : Space n} (hm1 : 1 ≤ m)
    (hterminal : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |q (Clipping.vector (Real.exp (-2 * c)) y)| ≤ 1 / 10)
    (hx : x ∈ closure (domain n m)) (hnear : dist x (point n (4 + length m, y)) ≤ Real.sqrt m) :
    |F x| ≤ 1 / 10 + ε + 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m := by
  obtain ⟨hz, ht⟩ := terminal_window_right hm1 hx hnear
  have hy : transverse n x ∈ closedBall (0 : Space n) (2 * Real.sqrt n) :=
    (closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hx).2
  have h := (terminal_profile_bound hc hq happrox hterminal hz ht hy).1
  have he : point n (4 + (axial n x - 4), transverse n x) = x := by
    rw [add_sub_cancel]
    exact point_coordinate n x
  rwa [he] at h

theorem terminal_local_left {x : Space (n + 1)} {y : Space n} (hm1 : 1 ≤ m)
    (hterminal : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |q (Clipping.vector (Real.exp (-2 * c)) y)| ≤ 1 / 10)
    (hx : x ∈ closure (domain n m)) (hnear : dist x (point n (-4 - length m, y)) ≤ Real.sqrt m) :
    |F x| ≤ 1 / 10 + ε + 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m := by
  obtain ⟨hz, ht⟩ := terminal_window_left hm1 hx hnear
  have hy : transverse n x ∈ closedBall (0 : Space n) (2 * Real.sqrt n) :=
    (closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hx).2
  have h := (terminal_profile_bound hc hq happrox hterminal hz ht hy).2
  have he : point n (-4 - (-axial n x - 4), transverse n x) = x := by
    rw [show -4 - (-axial n x - 4) = axial n x by ring]
    exact point_coordinate n x
  rwa [he] at h

end HotSpots.Wing
