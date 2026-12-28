import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Orthogonal form projections commute with the full weak eigenvalue
equation; a strict gap excludes their entire complementary component. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

theorem inner_remainder_of_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) (h : inner ℝ b (a - b) = 0) : inner ℝ a (a - b) = ‖a - b‖ ^ 2 := by
  have he := inner_sub_left (𝕜 := ℝ) a b (a - b)
  rw [h, sub_zero, real_inner_self_eq_norm_sq] at he
  exact he.symm

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) (P : graph W →L[ℝ] graph W)
  (hL : ∀ u v, inner ℝ (scalarMap W (P u)) (scalarMap W (v - P v)) = 0)
  (hE : ∀ u v, energy W (P u) (v - P v) = 0)

include hL in
theorem projection_scalar_selfadjoint (u v : graph W) :
    inner ℝ (scalarMap W (P u)) (scalarMap W v) =
      inner ℝ (scalarMap W u) (scalarMap W (P v)) := by
  have ha := hL u v
  have hb := hL v u
  rw [map_sub, inner_sub_right] at ha hb
  have he : inner ℝ (scalarMap W (P v)) (scalarMap W u) =
      inner ℝ (scalarMap W u) (scalarMap W (P v)) := real_inner_comm _ _
  have hf : inner ℝ (scalarMap W (P v)) (scalarMap W (P u)) =
      inner ℝ (scalarMap W (P u)) (scalarMap W (P v)) := real_inner_comm _ _
  rw [he, hf] at hb
  linarith

include hE in
theorem projection_energy_selfadjoint (u v : graph W) : energy W (P u) v = energy W u (P v) := by
  have ha := hE u v
  have hb := hE v u
  simp only [energy, map_sub, inner_sub_right] at ha hb
  change inner ℝ (gradientMap W (P u)) (gradientMap W v) =
    inner ℝ (gradientMap W u) (gradientMap W (P v))
  have he : inner ℝ (gradientMap W (P v)) (gradientMap W u) =
      inner ℝ (gradientMap W u) (gradientMap W (P v)) := real_inner_comm _ _
  have hf : inner ℝ (gradientMap W (P v)) (gradientMap W (P u)) =
      inner ℝ (gradientMap W (P u)) (gradientMap W (P v)) := real_inner_comm _ _
  rw [he, hf] at hb
  linarith

include hL hE in
theorem projection_weak_equation {μ : ℝ} {u : graph W}
    (hu : ∀ v, energy W u v = μ * inner ℝ (scalarMap W u) (scalarMap W v)) :
    ∀ v, energy W (P u) v = μ * inner ℝ (scalarMap W (P u)) (scalarMap W v) := by
  intro v
  rw [projection_energy_selfadjoint W P hE, hu, projection_scalar_selfadjoint W P hL]

include hL hE in
theorem projection_eigenfunction {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u)
    (hne : scalarMap W (P u) ≠ 0) : IsFormEigenfunction W μ (P u) := by
  refine ⟨hne, ?_⟩
  intro v
  rw [variational_energy]
  apply projection_weak_equation W P hL hE (v := v)
  intro z
  simpa only [variational_energy] using hu.2 z

include hL hE in
theorem projection_remainder_energy {μ : ℝ} {u : graph W}
    (hu : ∀ v, energy W u v = μ * inner ℝ (scalarMap W u) (scalarMap W v)) :
    energy W (u - P u) (u - P u) = μ * ‖scalarMap W (u - P u)‖ ^ 2 := by
  have hl := hL u u
  have he := hE u u
  have hweak := hu (u - P u)
  simp only [energy, map_sub] at hl he hweak ⊢
  have hs := inner_remainder_of_orthogonal (scalarMap W u) (scalarMap W (P u)) hl
  have hg := inner_remainder_of_orthogonal (gradientMap W u) (gradientMap W (P u)) he
  rw [real_inner_self_eq_norm_sq]
  exact hg.symm.trans (hweak.trans (congrArg (fun t : ℝ => μ * t) hs))

include hL hE in
theorem projection_exclusion (ho : IsOpen K) {μ c : ℝ}
    (hgap : ∀ v, c * ‖scalarMap W (v - P v)‖ ^ 2 ≤ energy W (v - P v) (v - P v))
    (hμ : μ < c) {u : graph W}
    (hu : ∀ v, energy W u v = μ * inner ℝ (scalarMap W u) (scalarMap W v)) : u = P u := by
  have hg := hgap u
  rw [projection_remainder_energy W P hL hE hu] at hg
  have hs : ‖scalarMap W (u - P u)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖scalarMap W (u - P u)‖]
  have hn : ‖scalarMap W (u - P u)‖ = 0 := by nlinarith [norm_nonneg (scalarMap W (u - P u))]
  apply scalarMap_injective W ho
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact norm_eq_zero.mp hn

end HotSpots.WeightedSobolev
