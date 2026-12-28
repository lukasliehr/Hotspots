import HotSpots.Spectrum.GroundState.PositiveBallPropagation

/-! The strong minimum dichotomy for continuous weak supersolutions follows
from local positive-ball propagation and connectedness of the convex domain. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology ContDiff NNReal

namespace HotSpots

variable {d : ℕ} {D : Set (Space d)} {U u : Space d → ℝ}
  {G : Space d → Space d} {K : ℝ≥0}

/-- A continuous nonnegative weak supersolution on a convex domain is either
identically zero or strictly positive at every interior point. -/
theorem continuous_weak_strong_minimum
    (hd : 0 < d) (hD : IsBoundedConvexDomain D)
    (hU : LipschitzOnWith K U D)
    (hu : HasH1Gradient D u G) (hucont : ContinuousOn u D)
    (hunonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x)
    (hsuper : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∀ x, 0 ≤ phi x) →
      0 ≤ ∫ x in D, Real.exp (-U x) * inner ℝ (G x) (gradient phi x)) :
    (∀ x ∈ D, u x = 0) ∨ (∀ x ∈ D, 0 < u x) := by
  have hnonneg : ∀ x ∈ D, 0 ≤ u x := by
    have heq : EqOn u (fun x => max (u x) 0) D := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hD.2.1 hucont
        (fun x hx => (hucont x hx).max continuousWithinAt_const)
      filter_upwards [hunonneg] with x hx
      exact (max_eq_left hx).symm
    intro x hx
    rw [heq hx]
    exact le_max_right _ _
  let P : Set (Space d) := D ∩ u ⁻¹' Ioi 0
  have hPopen : IsOpen P :=
    hucont.isOpen_inter_preimage hD.2.1 isOpen_Ioi
  by_cases hPempty : P = ∅
  · left
    intro x hxD
    apply le_antisymm
    · exact le_of_not_gt fun hx => by
        have : x ∈ P := ⟨hxD, hx⟩
        rw [hPempty] at this
        exact this
    · exact hnonneg x hxD
  · right
    have hPne : P.Nonempty := nonempty_iff_ne_empty.mpr hPempty
    have hclosed : closure P ∩ D ⊆ P := by
      rintro x ⟨hxcl, hxD⟩
      obtain ⟨eps, heps, hepsD⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (hD.2.1.mem_nhds hxD)
      have heps4 : 0 < eps / 4 := div_pos heps (by norm_num)
      obtain ⟨a, haBall, haP⟩ :=
        (mem_closure_iff_nhds.mp hxcl) (ball x (eps / 4))
          (Metric.ball_mem_nhds x heps4)
      have haD : a ∈ D := haP.1
      have hapos : 0 < u a := haP.2
      let R : ℝ := eps / 2
      have hR : 0 < R := div_pos heps (by norm_num)
      have houter : closedBall a R ⊆ D := by
        intro y hy
        apply hepsD
        rw [mem_closedBall] at hy ⊢
        have htri : dist y x ≤ dist y a + dist a x := dist_triangle y a x
        have hax : dist a x < eps / 4 := by
          simpa only [mem_ball, dist_comm] using haBall
        dsimp only [R] at hy
        linarith
      have hxBall : x ∈ ball a R := by
        rw [mem_ball, dist_comm]
        dsimp only [R]
        have hax : dist a x < eps / 4 := by
          simpa only [mem_ball, dist_comm] using haBall
        linarith
      let delta : ℝ := u a / 2
      have hdelta : 0 < delta := div_pos hapos (by norm_num)
      have hdelta_lt : delta < u a := by
        dsimp only [delta]
        linarith
      have hua : ContinuousAt u a :=
        (hucont a haD).continuousAt (hD.2.1.mem_nhds haD)
      have hposNhds : u ⁻¹' Ioi delta ∈ 𝓝 a :=
        hua (Ioi_mem_nhds hdelta_lt)
      obtain ⟨rho, hrho, hrhoPos⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp hposNhds
      let r : ℝ := min (rho / 2) (R / 2)
      have hr : 0 < r := by
        dsimp only [r]
        exact lt_min (div_pos hrho (by norm_num)) (div_pos hR (by norm_num))
      have hrR : r < R := by
        have hle : r ≤ R / 2 := min_le_right _ _
        linarith
      have hrho_le : r ≤ rho := by
        exact (min_le_left _ _).trans (div_le_self hrho.le (by norm_num))
      have hinner : ∀ y ∈ closedBall a r, delta ≤ u y := by
        intro y hy
        have hyrho : y ∈ closedBall a rho :=
          closedBall_subset_closedBall hrho_le hy
        exact (hrhoPos hyrho : delta < u y).le
      have hprop := positive_ball_propagation hd hD hU hu hucont hnonneg hsuper
        hr hrR hdelta houter hinner
      exact ⟨hxD, hprop.2 x hxBall⟩
    have hDP : D ⊆ P :=
      hD.2.2.2.isPreconnected.subset_of_closure_inter_subset hPopen
        (hPne.mono fun x hx => ⟨hx.1, hx⟩) hclosed
    intro x hxD
    exact (hDP hxD).2

end HotSpots
