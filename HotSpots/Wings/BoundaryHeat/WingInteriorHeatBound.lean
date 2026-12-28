import HotSpots.Wings.BoundaryHeat.WingHeatOperator
import HotSpots.Wings.BoundaryHeat.WingProfileLocalBounds

/-! A quantitative hot-point bound for the actual full wing heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeightedSobolev WeakTransport
local instance hotWingCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) := wingHeatCompact n m
local instance hotWingFinite (n : ℕ) (m : ℝ) : IsFiniteMeasure (volume.restrict (domain n m)) := wingHeatFinite n m
local instance hotBallCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) := wingBallCompact n R
local instance hotBallFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) := wingBallFinite n R

theorem interior_heat_bound {n : ℕ} (hn : 0 < n) {m c ε : ℝ} {Q : ℝ≥0}
    (hm : 0 < m) (hm1 : 1 ≤ m) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (φ : C(closure (domain n m), ℝ)) (q : C(closure (GaussianBall.ouDomain n), ℝ))
    {F : Space (n + 1) → ℝ} {q0 : Space n → ℝ}
    (hF : ∀ x, φ x = F x.val) (hq : ∀ x, q x = q0 x.val)
    (hLip : LipschitzOnWith Q q0 (closedBall 0 (2 * Real.sqrt n)))
    (hφ1 : ∀ x, |φ x| ≤ 1) (hq1 : ∀ x, |q x| ≤ 1)
    (happrox : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) - q0 (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| ≤ ε ∧
      abs (|F (point n (-4 - z, y))| - |q0 (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)|) ≤ ε)
    (t : ℝ≥0) :
    |heat hn hm t φ ⟨hotPoint n m, hotPoint_mem hn hm1⟩ -
      OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t q
        ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩| ≤
      ε + (4 * Q * c * (2 * Real.sqrt n) + 16 * (n + 1) * (t : ℝ)) / m := by
  let a : closure (domain n m) := ⟨hotPoint n m, hotPoint_mem hn hm1⟩
  let f : C(closure (domain n m), ℝ) := φ - transverseLift q
  have hlocal : ∀ x : closure (domain n m), dist x.val a.val ≤ Real.sqrt m / 2 →
      |f x| ≤ ε + 4 * Q * c * (2 * Real.sqrt n) / m := by
    intro x hx
    change |φ x - q (transverseProjection x)| ≤ _
    rw [hF, hq]
    exact hot_local_bound hm hc hLip happrox x.property hx
  have hglobal : ∀ x : closure (domain n m), |f x| ≤ 2 := by
    intro x
    change |φ x - q (transverseProjection x)| ≤ 2
    have h := abs_sub (φ x) (q (transverseProjection x))
    linarith only [h, hφ1 x, hq1 (transverseProjection x)]
  have hh := OrdinaryHeat.heat_abs_local_bound (Nat.succ_pos n) (domain_isBoundedConvex hn hm)
    a t f (div_pos (Real.sqrt_pos.mpr hm) (by norm_num)) (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    hlocal hglobal
  change |heat hn hm t f a| ≤ _ at hh
  change |heat hn hm t (φ - transverseLift q) a| ≤ _ at hh
  rw [map_sub, ContinuousMap.sub_apply, heat_transverseLift] at hh
  change |heat hn hm t φ a - OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t q (transverseProjection a)| ≤ _ at hh
  have hproj : transverseProjection a = ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩ := by
    apply Subtype.ext
    change transverse n (point n (4 + Real.sqrt m, 0)) = 0
    exact transverse_point _ _
  rw [hproj] at hh
  apply hh.trans_eq
  rw [div_pow, Real.sq_sqrt hm.le]
  push_cast
  ring

end HotSpots.Wing
