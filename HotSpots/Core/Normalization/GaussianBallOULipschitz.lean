import HotSpots.Core.ProductMixing.GaussianBallOUMixing

/-! Exponential Lipschitz contraction of the actual Gaussian-ball Neumann heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal
namespace HotSpots.GaussianBall

theorem actual_transverse_ou_lipschitz (k : ℕ) (L : ℝ≥0)
    (f : C(closure (ouDomain (k + 1)), ℝ)) (hf : LipschitzWith L f) (t : ℝ≥0) :
    letI : CompactSpace (closure (ouDomain (k + 1))) :=
      isCompact_iff_compactSpace.mp (ouDomain_bounded (k + 1)).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (ouDomain (k + 1))) :=
      ⟨by simpa using (ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
    ∃ F : C(closure (ouDomain (k + 1)), ℝ),
      WeightedSobolev.closureInput (ouWeight (n := k + 1) (by omega))
          (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1)) F =
        WeightedSobolev.neumannHeat (ouWeight (n := k + 1) (by omega)) (by omega)
          (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1))
          (ouDomain_convex (k + 1)) (ouDomain_nonempty (by omega)) t
          (WeightedSobolev.closureInput (ouWeight (n := k + 1) (by omega))
            (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1)) f) ∧
      LipschitzWith ⟨(L : ℝ) * Real.exp (-2 * (t : ℝ)), by positivity⟩ F := by
  let n : ℕ := k + 1
  have hn : 0 < n := by simp [n]
  let R := radius n
  have hR : 0 < R := radius_pos hn
  let D := ouDomain n
  let W : WeightedSobolev.Weight D := ouWeight hn
  let U : Space n → ℝ := potential n R
  let q : Space n → ℝ := ClassicalPDE.radiusSquare 0
  have ho : IsOpen D := ouDomain_open n
  have hb : Bornology.IsBounded D := ouDomain_bounded n
  have hc : Convex ℝ D := ouDomain_convex n
  have hne : D.Nonempty := ouDomain_nonempty hn
  letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hDq : {x : Space n | q x < R ^ 2} = D := by
    simpa only [q, D, ouDomain, R] using quadratic_sublevel_eq_ball hR
  have hq : ContDiff ℝ ∞ q := ClassicalPDE.radiusSquare_smooth 0
  have hqc : ConvexOn ℝ univ q := quadratic_convex n
  have hgq : ∀ x, q x = R ^ 2 → gradient q x ≠ 0 := by
    intro x hx
    exact quadratic_boundary_gradient_ne_zero hR hx
  have hdensity : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x) :=
    Eventually.of_forall (potential_density n hn hR)
  have hmono : ∀ x y, x ∈ D → y ∈ D →
      2 * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y) := by
    intro x y _ _
    exact (potential_monotone n R x y).le
  obtain ⟨F, hF, hLip⟩ := WeightedSobolev.actual_neumann_twoPoint_contraction_of_domain_eq
    (n := k) (D := D) (q := q) (U := U) (c := R ^ 2) (ρ := 2)
    hDq.symm hq hqc ho hb hc hne hgq isOpen_univ (by simp) (potential_smooth n R).contDiffOn
    W hdensity (by norm_num) hmono f hf t
  exact ⟨F, hF, hLip⟩

end HotSpots.GaussianBall
