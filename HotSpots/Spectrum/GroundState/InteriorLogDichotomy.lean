import HotSpots.Spectrum.GroundState.LogVarianceDichotomy
import HotSpots.Sobolev.Compactness.ConvexCellPoincare

/-! A cutoff and Poincare give the zero-or-positive alternative on interior balls. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace HotSpots.LogEnergy

theorem zero_or_positive_inner_ball {d : ℕ} {K : Set (Space d)}
    (W : WeightedSobolev.Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient K f G) (hp : ∀ᵐ x ∂W.measure, 0 ≤ f x) {ν : ℝ} (hν : 0 ≤ ν)
    (heigen : ∀ (v : Space d → ℝ) (H : Space d → Space d), HasH1Gradient K v H →
      HasCompactSupport v → tsupport v ⊆ K →
        (∫ x, inner ℝ (G x) (H x) ∂W.measure) = ν * ∫ x, f x * v x ∂W.measure)
    {a : Space d} {r : ℝ} (hr : 0 < r) (hball : closedBall a (2 * r) ⊆ K) :
    (∀ᵐ x ∂volume.restrict (ball a r), f x = 0) ∨
      (∀ᵐ x ∂volume.restrict (ball a r), 0 < f x) := by
  let η : ContDiffBump a := ⟨r, 2 * r, hr, by linarith⟩
  have hηs : tsupport (η : Space d → ℝ) ⊆ K := by rw [η.tsupport_eq]; exact hball
  have hUK : ball a r ⊆ K :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : r ≤ 2 * r))).trans hball
  have hηone : ∀ x ∈ ball a r, η x = 1 := fun x hx => η.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hUb : Bornology.IsBounded (ball a r) := isBounded_ball
  let : IsFiniteMeasure (volume.restrict (ball a r)) :=
    ⟨by simpa using hUb.measure_lt_top (μ := volume)⟩
  let M : ℝ := 4 * ((W.upper : ℝ) / (W.lower : ℝ)) * ∫ x in K, ‖gradient (η : Space d → ℝ) x‖ ^ 2
  have hlog (ε : ℝ) (hε : 0 < ε) :
      HasH1Gradient (ball a r) (fun x => Real.log (f x + ε)) (fun x => (f x + ε)⁻¹ • G x) ∧
        (∫ x in ball a r, ‖(f x + ε)⁻¹ • G x‖ ^ 2) ≤ M :=
    logarithm_local_bound W ho hb hc hn hf hp hν heigen η.contDiff η.hasCompactSupport hηs
      isOpen_ball.measurableSet hUK hηone hε
  have hdiam : ∀ x ∈ ball a r, ∀ y ∈ ball a r, dist x y ≤ 2 * r := by
    intro x hx y hy
    have ht := dist_triangle x a y
    have hx' : dist x a < r := hx
    have hy' : dist y a < r := hy
    rw [dist_comm a y] at ht
    linarith
  apply zero_or_positive_of_log_variance (volume.restrict (ball a r))
    (hf.restrict hUK).1.aestronglyMeasurable.aemeasurable
    ((W.ae_iff.mp hp).filter_mono (ae_mono (Measure.restrict_mono hUK le_rfl)))
    (fun ε hε => (hlog ε hε).1.1) (((2 : ℝ) ^ d / 2) * (2 * r) ^ 2 * M)
  intro ε hε
  exact (ConvexDomain.cell_poincare isOpen_ball hUb (convex_ball a r) (nonempty_ball.mpr hr)
    (hlog ε hε).1 hdiam).trans (mul_le_mul_of_nonneg_left (hlog ε hε).2 (by positivity))

end HotSpots.LogEnergy
