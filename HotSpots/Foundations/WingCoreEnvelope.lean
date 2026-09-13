import HotSpots.Foundations.CoreFullEnvelope
import HotSpots.Foundations.WingHeatOperator

/-! Actual core envelopes dominate every point of the approximating wing profile. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.Wing
open WeakTransport Cylinder WeightedSobolev CoreCold

theorem clipping_time_lower {c a t : ℝ} (hc : 0 ≤ c) (ha : Real.exp (-2 * c) = a)
    (ht : t ≤ 1) : a ≤ Real.exp (-2 * c * t) := by
  rw [← ha]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem core_profile_envelope {n : ℕ} (hn : 0 < n) {D b β astar c m ε : ℝ}
    {ψ : ℝ → ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b)
    (u : NormalizedCore hD hψ hb β hn) (hm : 0 < m) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hstar : 0 < astar) (hca : Real.exp (-2 * c) = astar)
    (hodd : ∀ z ∈ closure (CorePotential.core n), u.value (reflection n z) = -u.value z)
    (S : C(closure (GaussianBall.ouDomain n), ℝ))
    (hSf : ∀ y, fiberSup 4 u.value y.val ≤ S y)
    (hSc : ∀ (a : ℝ) (ha : a ∈ Icc astar 1), ∀ y,
      Clipping.onClosure hn (CoreTransverse.face hD hψ hb β hn u) ⟨hstar.le.trans ha.1, ha.2⟩ y ≤ S y)
    {F : Space (n + 1) → ℝ}
    (hcore : EqOn F u.value (closure (CorePotential.core n)))
    (happrox : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) - u.value (point n (4, Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))| ≤ ε ∧
      abs (|F (point n (-4 - z, y))| - |u.value (point n (4, Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))|) ≤ ε) :
    ∀ x : closure (domain n m), |F x.val| ≤ S (transverseProjection x) + ε := by
  let g := closureExtend S
  have hy' {y : Space n} (hy : y ∈ closedBall 0 (2 * Real.sqrt n)) : y ∈ closure (GaussianBall.ouDomain n) := by
    change y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n))
    rwa [closure_ball (0 : Space n) (ProductGaussian.core_radius_pos hn).ne']
  have hq0 : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n), 0 ≤ u.value (point n (4, y)) := by
    intro y hy
    exact (normalizedCore_bounds hD hψ hb β hn u _ (point_mem_closure IntervalBaseline.length_pos (by norm_num) (hy' hy))).1
  have hcoreB : ∀ a ∈ Icc (-4 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (a, y))| ≤ g y := by
    intro a ha y hy
    rw [hcore (core_point_mem_closure hn ha hy)]
    exact (full_core_fiber_bound hn u.continuous hodd ha hy).trans
      ((hSf ⟨y, hy' hy⟩).trans_eq (closureExtend_apply S (hy' hy)).symm)
  have hclipB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      u.value (point n (4, Clipping.vector (Real.exp (-2 * c * t)) y)) ≤ g y := by
    intro t ht y hy
    have ha : Real.exp (-2 * c * t) ∈ Icc astar 1 :=
      ⟨clipping_time_lower hc hca ht.2, (clipping_time_range hc ht.1).2⟩
    have hh := hSc _ ha ⟨y, hy' hy⟩
    exact hh.trans_eq (closureExtend_apply S (hy' hy)).symm
  have hh := clipping_envelope hm hc hε hq0 hcoreB hclipB happrox
  intro x
  have h := hh x.val x.property
  change |F x.val| ≤ closureExtend S (transverseProjection x).val + ε at h
  rw [closureExtend_apply S (transverseProjection x).property] at h
  exact h

end HotSpots.Wing
