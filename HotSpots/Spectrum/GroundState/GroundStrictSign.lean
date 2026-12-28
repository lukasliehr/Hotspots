import HotSpots.Spectrum.GroundState.SubspaceEigenPositive
import HotSpots.Heat.Semigroup.TruncationTests
import HotSpots.Core.Interval.FormGroundState

/-! A lowest eigenfunction has one strict sign, by testing its negative part. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

theorem lowest_eigen_strict_sign {d : ℕ} {K : Set (Space d)}
    (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) (S : Submodule ℝ (graph W))
    (hTest : ∀ (f : Space d → ℝ) (G : Space d → Space d) (hf : HasH1Gradient K f G),
      HasCompactSupport f → tsupport f ⊆ K → ofHasH1Gradient W hf ∈ S)
    (hNeg : ∀ u : S, negativePart W ho hb hc hn u.val ∈ S)
    {ν : ℝ} (hmin : ∀ v : S, ν * ‖subspaceScalarMap W S v‖ ^ 2 ≤
      Variational.energy (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) v v)
    {u : S} (hu : Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν u) :
    (∀ᵐ x ∂W.measure, 0 < scalarMap W u.val x) ∨ (∀ᵐ x ∂W.measure, scalarMap W u.val x < 0) := by
  let v : S := ⟨negativePart W ho hb hc hn u.val, hNeg u⟩
  by_cases hz : scalarMap W (negativePart W ho hb hc hn u.val) = 0
  · exact Or.inl (subspace_eigen_positive W ho hb hc hn S hTest hu
      (nonneg_of_negativePart_zero W ho hb hc hn u.val hz))
  · have htest : energy W u.val (negativePart W ho hb hc hn u.val) =
        ν * inner ℝ (scalarMap W u.val) (scalarMap W (negativePart W ho hb hc hn u.val)) :=
      (subspace_variational_energy W S u v).symm.trans (hu.2 v)
    rw [negativePart_energy, negativePart_inner] at htest
    have he : Variational.energy (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) v v =
        ν * ‖subspaceScalarMap W S v‖ ^ 2 := by
      rw [subspace_variational_energy W S v v]
      change energy W (negativePart W ho hb hc hn u.val) (negativePart W ho hb hc hn u.val) =
        ν * ‖scalarMap W (negativePart W ho hb hc hn u.val)‖ ^ 2
      linarith only [htest]
    have hv : Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν v :=
      Variational.eigenfunction_of_attains_lower_bound _ ν v hz hmin he
    have hvp := subspace_eigen_positive W ho hb hc hn S hTest hv (negativePart_nonneg W ho hb hc hn u.val)
    right
    filter_upwards [hvp, negativePart_scalar W ho hb hc hn u.val] with x hx hvx
    change 0 < scalarMap W (negativePart W ho hb hc hn u.val) x at hx
    rw [hvx] at hx
    rcases lt_max_iff.mp hx with hneg | hfalse
    · exact neg_pos.mp hneg
    · exact (lt_irrefl 0 hfalse).elim

end HotSpots.WeightedSobolev
