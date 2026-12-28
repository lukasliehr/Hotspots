import HotSpots.Heat.Gradient.ActualNeumannGradient

/-! The actual eigenfunction gradient theorem specialized to a positive
constant density.  This is the form used by the normalized unweighted
polynomial barrels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hc : Convex ℝ D) (hn : D.Nonempty)

include hd ho hb hc hn

theorem actual_neumann_eigen_gradient_of_constant_density
    {c : ℝ} (hcpos : 0 < c)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = c)
    {nu : ℝ} (hnu : 0 < nu) {u : graph W} (hu : IsFormEigenfunction W nu u) :
    ClosureLipschitz W
      ⟨Real.sqrt (Real.exp 1 * nu) *
        (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal, by positivity⟩
      (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal (scalarMap W u) ∧
    eLpNorm (gradientMap W u) (⊤ : ENNReal) W.measure ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1 * nu) *
        (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal) := by
  let U : Space d → ℝ := fun _ => -Real.log c
  have hUlip : LipschitzOnWith (0 : ℝ≥0) U D :=
    LipschitzOnWith.of_dist_le_mul (by intros; simp [U])
  have hUconv : ConvexOn ℝ D U := convexOn_const (-Real.log c) hc
  have hweight : ∀ᵐ x ∂volume.restrict D,
      (W.density x : ℝ) = Real.exp (-U x) := by
    filter_upwards [hw] with x hx
    rw [hx]
    dsimp only [U]
    rw [neg_neg, Real.exp_log hcpos]
  exact actual_neumann_eigen_gradient W hd ho hb hc hn hUlip hUconv hweight hnu hu

end HotSpots.WeightedSobolev
