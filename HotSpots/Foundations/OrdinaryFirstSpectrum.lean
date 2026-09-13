import HotSpots.Foundations.DirichletSpectrum

/-! The ordinary weighted construction has exactly the original source eigenstates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace HotSpots.OrdinaryNeumann
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

theorem eigen_iff {μ : ℝ} {f : Space d → ℝ} :
    Weighted.IsEigenfunction (weight D) μ f ↔ IsNeumannEigenfunction D μ f := by
  unfold Weighted.IsEigenfunction IsNeumannEigenfunction
  rw [weight, BoundedWeight.one_measure]

theorem first_value_eq (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty) {μ : ℝ} {f : Space d → ℝ}
    (hf : IsFirstNeumannEigenfunction D μ f) :
    μ = Variational.formValue (scalarMap (weight D)) (convexSpectrum (weight D) hd ho hb hc hn) 1 := by
  apply le_antisymm
  · exact hf.2.2 _ _ (convexSpectrum_first_positive _ hd ho hb hc hn)
      (eigen_iff.mp (convexSpectrum_neumann (weight D) hd ho hb hc hn 1))
  · exact convexSpectrum_first_le (weight D) hd ho hb hc hn hf.1 (eigen_iff.mpr hf.2.1)

end HotSpots.OrdinaryNeumann
