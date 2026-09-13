import HotSpots.Foundations.WeightedTruncation
import HotSpots.Foundations.WeightedEigenfunctionBridge

/-! Exact positive-part self-testing and nonzeroness for mean-zero graph pairs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem positivePart_energy_pairing (u : graph W) :
    energy W u (positivePart W ho hb hc hn u) =
      energy W (positivePart W ho hb hc hn u) (positivePart W ho hb hc hn u) := by
  rw [energy_integral, energy_integral]
  apply integral_congr_ae
  filter_upwards [positivePart_gradient W ho hb hc hn u] with x hx
  rw [hx]
  split_ifs <;> simp

theorem positivePart_scalar_pairing (u : graph W) :
    inner ℝ (scalarMap W u) (scalarMap W (positivePart W ho hb hc hn u)) =
      ‖scalarMap W (positivePart W ho hb hc hn u)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positivePart_scalar W ho hb hc hn u] with x hx
  rw [hx]
  by_cases h : 0 ≤ scalarMap W u x
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]
    simp

theorem positivePart_eigen_energy {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) :
    energy W (positivePart W ho hb hc hn u) (positivePart W ho hb hc hn u) =
      μ * ‖scalarMap W (positivePart W ho hb hc hn u)‖ ^ 2 := by
  have hh := hu.2 (positivePart W ho hb hc hn u)
  rwa [variational_energy, positivePart_energy_pairing, positivePart_scalar_pairing] at hh

theorem positivePart_scalar_ne_zero [IsFiniteMeasure (volume.restrict D)]
    {u : graph W} (hu : scalarMap W u ≠ 0)
    (hm : (∫ x, scalarMap W u x ∂W.measure) = 0) :
    scalarMap W (positivePart W ho hb hc hn u) ≠ 0 := by
  intro hp
  have hle : ∀ᵐ x ∂W.measure, scalarMap W u x ≤ 0 := by
    have hh := positivePart_scalar W ho hb hc hn u
    rw [hp] at hh
    filter_upwards [hh, Lp.coeFn_zero ℝ 2 W.measure] with x hx hz
    rw [hz] at hx
    exact (le_max_left _ _).trans hx.symm.le
  have hi : Integrable (fun x => -scalarMap W u x) W.measure :=
    ((Lp.memLp (scalarMap W u)).integrable (by norm_num)).neg
  have hnonneg : ∀ᵐ x ∂W.measure, 0 ≤ -scalarMap W u x := hle.mono fun _ h => neg_nonneg.mpr h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp (by rw [integral_neg, hm, neg_zero])
  apply hu
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℝ 2 W.measure] with x hx he
  rw [he]
  exact neg_eq_zero.mp hx

end HotSpots.WeightedSobolev
