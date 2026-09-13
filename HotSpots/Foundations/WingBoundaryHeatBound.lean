import HotSpots.Foundations.WingTerminalHeatBound
import HotSpots.Foundations.WingProfileLocalBounds

/-! The complete boundary of the wing satisfies the actual heat bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeightedSobolev WeakTransport
local instance boundaryWingCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) := wingHeatCompact n m
local instance boundaryWingFinite (n : ℕ) (m : ℝ) : IsFiniteMeasure (volume.restrict (domain n m)) := wingHeatFinite n m
local instance boundaryBallCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) := wingBallCompact n R
local instance boundaryBallFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) := wingBallFinite n R

theorem frontier_cases {n : ℕ} {m : ℝ} {x : Space (n + 1)}
    (hx : x ∈ frontier (domain n m)) :
    axial n x = 4 + length m ∨ axial n x = -4 - length m ∨
      ‖transverse n x‖ = 2 * Real.sqrt n := by
  have hcoord := closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n)
    (frontier_subset_closure hx)
  change axial n x ∈ Icc (-4 - length m) (4 + length m) ∧
    transverse n x ∈ closedBall (0 : Space n) (2 * Real.sqrt n) at hcoord
  by_cases hp : axial n x = 4 + length m
  · exact Or.inl hp
  by_cases hm : axial n x = -4 - length m
  · exact Or.inr (Or.inl hm)
  by_cases hy : ‖transverse n x‖ = 2 * Real.sqrt n
  · exact Or.inr (Or.inr hy)
  have hxin : x ∈ domain n m := by
    change axial n x ∈ Ioo (-4 - length m) (4 + length m) ∧ transverse n x ∈ ball 0 (2 * Real.sqrt n)
    exact ⟨⟨lt_of_le_of_ne hcoord.1.1 (Ne.symm hm), lt_of_le_of_ne hcoord.1.2 hp⟩,
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hcoord.2) hy)⟩
  exact False.elim ((disjoint_frontier_iff_isOpen.mpr (domain_open n m)).le_bot ⟨hx, hxin⟩)

theorem boundary_heat_bound {n : ℕ} (hn : 0 < n) {m c ε K δ T : ℝ} {Q : ℝ≥0}
    (hm : 0 < m) (hm1 : 1 ≤ m) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (φ : C(closure (domain n m), ℝ)) (S : C(closure (GaussianBall.ouDomain n), ℝ))
    {F : Space (n + 1) → ℝ} {q0 : Space n → ℝ}
    (hF : ∀ x, φ x = F x.val)
    (hLip : LipschitzOnWith Q q0 (closedBall 0 (2 * Real.sqrt n)))
    (hφ1 : ∀ x, |φ x| ≤ 1)
    (happrox : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) - q0 (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)| ≤ ε ∧
      abs (|F (point n (-4 - z, y))| - |q0 (Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y)|) ≤ ε)
    (hterminal : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |q0 (Clipping.vector (Real.exp (-2 * c)) y)| ≤ 1 / 10)
    (henvelope : ∀ x, |φ x| ≤ S (transverseProjection x) + ε)
    (hS : ∀ t : ℝ≥0, δ ≤ t → (t : ℝ) ≤ T → ∀ y : closure (GaussianBall.ouDomain n),
      ‖y.val‖ = 2 * Real.sqrt n →
        OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t S y ≤ 1 / 10 + K / n)
    (t : ℝ≥0) (htδ : δ ≤ t) (htT : (t : ℝ) ≤ T)
    (x : closure (domain n m)) (hx : x.val ∈ frontier (domain n m)) :
    |heat hn hm t φ x| ≤ 1 / 10 + K / n + ε +
      4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m + 2 * (n + 1) * T / m := by
  rcases frontier_cases hx with hright | hleft | hside
  · have h := terminal_heat_bound hn hm hm1 hc hε φ hF hLip hφ1 happrox hterminal x (Or.inl hright) t
    have ht := mul_le_mul_of_nonneg_left htT (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) / m)
    have hk : 0 ≤ K / (n : ℝ) := by positivity
    have ht' : 2 * ((n : ℝ) + 1) * (t : ℝ) / m ≤ 2 * ((n : ℝ) + 1) * T / m := by
      simpa only [div_mul_eq_mul_div] using ht
    linarith only [h, ht', hk]
  · have h := terminal_heat_bound hn hm hm1 hc hε φ hF hLip hφ1 happrox hterminal x (Or.inr hleft) t
    have ht := mul_le_mul_of_nonneg_left htT (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) / m)
    have hk : 0 ≤ K / (n : ℝ) := by positivity
    have ht' : 2 * ((n : ℝ) + 1) * (t : ℝ) / m ≤ 2 * ((n : ℝ) + 1) * T / m := by
      simpa only [div_mul_eq_mul_div] using ht
    linarith only [h, ht', hk]
  · have h := (heat_abs_le_transverse hn hm t φ S ε henvelope x).trans
      (add_le_add (hS t htδ htT (transverseProjection x) hside) (le_refl ε))
    have ht : 0 ≤ T := t.coe_nonneg.trans htT
    have hcold : 0 ≤ 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m := by positivity
    have htime : 0 ≤ 2 * ((n : ℝ) + 1) * T / m := by positivity
    linarith only [h, hcold, htime]

end HotSpots.Wing
