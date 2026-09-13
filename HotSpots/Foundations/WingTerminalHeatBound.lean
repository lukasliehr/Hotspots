import HotSpots.Foundations.WingHeatOperator
import HotSpots.Foundations.WingProfileLocalBounds

/-! Quantitative terminal-face bounds for the actual full wing heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeightedSobolev WeakTransport
local instance terminalWingCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) := wingHeatCompact n m
local instance terminalWingFinite (n : ℕ) (m : ℝ) : IsFiniteMeasure (volume.restrict (domain n m)) := wingHeatFinite n m
local instance terminalBallCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) := wingBallCompact n R
local instance terminalBallFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) := wingBallFinite n R

theorem terminal_heat_bound {n : ℕ} (hn : 0 < n) {m c ε : ℝ} {Q : ℝ≥0}
    (hm : 0 < m) (hm1 : 1 ≤ m) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (φ : C(closure (domain n m), ℝ)) {F : Space (n + 1) → ℝ} {q0 : Space n → ℝ}
    (hF : ∀ x, φ x = F x.val)
    (hLip : LipschitzOnWith Q q0 (closedBall 0 (2 * Real.sqrt n)))
    (hφ1 : ∀ x, |φ x| ≤ 1)
    (happrox : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) - q0 (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| ≤ ε ∧
      abs (|F (point n (-4 - z, y))| - |q0 (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)|) ≤ ε)
    (hterminal : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |q0 (Clipping.vector (Real.exp (-2 * c)) y)| ≤ 1 / 10)
    (a : closure (domain n m))
    (ha : axial n a.val = 4 + length m ∨ axial n a.val = -4 - length m)
    (t : ℝ≥0) :
    |heat hn hm t φ a| ≤ 1 / 10 + ε + 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m +
      2 * (n + 1) * (t : ℝ) / m := by
  have hlocal : ∀ x : closure (domain n m), dist x.val a.val ≤ Real.sqrt m →
      |φ x| ≤ 1 / 10 + ε + 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m := by
    intro x hx
    rw [hF]
    rcases ha with ha | ha
    · have he : point n (4 + length m, transverse n a.val) = a.val := by
        rw [← ha]
        exact point_coordinate n a.val
      apply terminal_local_right hc hLip happrox hm1 hterminal x.property
      rwa [he]
    · have he : point n (-4 - length m, transverse n a.val) = a.val := by
        rw [← ha]
        exact point_coordinate n a.val
      apply terminal_local_left hc hLip happrox hm1 hterminal x.property
      rwa [he]
  have hh := OrdinaryHeat.heat_abs_local_bound (Nat.succ_pos n) (domain_isBoundedConvex hn hm)
    a t φ (Real.sqrt_pos.mpr hm) (by positivity) (by norm_num : (0 : ℝ) ≤ 1) hlocal hφ1
  change |heat hn hm t φ a| ≤ _ at hh
  apply hh.trans_eq
  rw [Real.sq_sqrt hm.le]
  push_cast
  ring

end HotSpots.Wing
