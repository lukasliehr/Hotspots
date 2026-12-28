import HotSpots.Core.Interval.FormGroundProjection

/-! The energy of an orthogonal eigenfunction remainder. -/
noncomputable section
set_option autoImplicit false
namespace HotSpots.Variational
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem eigen_remainder_energy (J : V →L[ℝ] H) {ev : ℝ} {g : V}
    (hg : IsEigenfunction J ev g) (u : V) :
    let c := inner ℝ (J u) (J g) / ‖J g‖ ^ 2
    energy J (u - c • g) (u - c • g) =
      energy J u u - ev * ‖J u‖ ^ 2 + ev * ‖J u - c • J g‖ ^ 2 := by
  dsimp only
  let c := inner ℝ (J u) (J g) / ‖J g‖ ^ 2
  have hEg : energy J g g = ev * ‖J g‖ ^ 2 := by
    rw [hg.2, real_inner_self_eq_norm_sq]
  have hEu : energy J g u = ev * inner ℝ (J u) (J g) := by
    rw [hg.2, ← real_inner_comm (J g) (J u)]
  have hEu' : energy J u g = ev * inner ℝ (J u) (J g) := (energy_comm J u g).trans hEu
  have hE : energy J (u - c • g) (u - c • g) =
      energy J u u - 2 * c * ev * inner ℝ (J u) (J g) + c ^ 2 * ev * ‖J g‖ ^ 2 := by
    calc
      _ = energy J u u - c * energy J u g - c * energy J g u + c ^ 2 * energy J g g := by
        simp only [energy, map_sub, map_smul, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right]
        ring
      _ = _ := by rw [hEg, hEu, hEu']; ring
  have hnorm : ‖J u - c • J g‖ ^ 2 = ‖J u‖ ^ 2 -
      2 * c * inner ℝ (J u) (J g) + c ^ 2 * ‖J g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← real_inner_comm (J g) (J u), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  change energy J (u - c • g) (u - c • g) = _
  rw [hE, hnorm]
  ring

end HotSpots.Variational
