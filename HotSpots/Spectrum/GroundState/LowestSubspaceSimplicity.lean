import HotSpots.Spectrum.GroundState.GroundStrictSign
import HotSpots.Spectrum.GroundState.FormSignSimplicity

/-! Positivity and simplicity for an attained lowest value of an actual
weighted Sobolev subspace containing the compactly supported weak tests.
Stability under the negative part suffices. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
  (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty) (S : Submodule ℝ (graph W))
  (hclosed : IsClosed (S : Set (graph W)))
  (hTest : ∀ (f : Space d → ℝ) (G : Space d → Space d) (hf : HasH1Gradient K f G),
    HasCompactSupport f → tsupport f ⊆ K → ofHasH1Gradient W hf ∈ S)
  (hNeg : ∀ u : S, negativePart W ho hb hc hn u.val ∈ S)
  {ν : ℝ} (hmin : ∀ v : S, ν * ‖subspaceScalarMap W S v‖ ^ 2 ≤
    Variational.energy (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) v v)

include ho hb hc hn hclosed hTest hNeg hmin

theorem lowest_eigen_proportional (u v : S)
    (hu : Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν u)
    (hv : Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν v) :
    ∃ c : ℝ, v = c • u := by
  let : CompleteSpace S := hclosed.completeSpace_coe
  apply Variational.proportional_of_strict_sign (V := S)
    (subspaceScalarMap W S) (subspaceScalarMap_injective W S ho) ν _ u v hu hv
  intro w hw
  exact lowest_eigen_strict_sign W ho hb hc hn S hTest hNeg hmin hw

theorem attained_lowest_simple (u : S) (hu : subspaceScalarMap W S u ≠ 0)
    (he : Variational.energy (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) u u =
      ν * ‖subspaceScalarMap W S u‖ ^ 2) :
    0 ≤ ν ∧ ∃ h : S,
      Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν h ∧
      (∀ᵐ x ∂W.measure, 0 < scalarMap W h.val x) ∧
      ∀ v : S, Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν v →
        ∃ c : ℝ, v = c • h := by
  have hue : Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν u := by
    apply Variational.eigenfunction_of_attains_lower_bound (V := S) (H := ScalarL2 W)
      (subspaceScalarMap W S) ν u
    · exact hu
    · exact hmin
    · exact he
  have hν : 0 ≤ ν := hue.eigenvalue_nonneg (subspace_energy_nonneg W S u)
  have hex : ∃ h : S,
      Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν h ∧
      (∀ᵐ x ∂W.measure, 0 < scalarMap W h.val x) := by
    rcases lowest_eigen_strict_sign W ho hb hc hn S hTest hNeg hmin hue with hp | hn'
    · exact ⟨u, hue, hp⟩
    · refine ⟨-u, hue.neg, ?_⟩
      change ∀ᵐ x ∂W.measure, 0 < subspaceScalarMap W S (-u) x
      rw [map_neg]
      exact OrderL2.neg_ae_pos_of_ae_neg (subspaceScalarMap W S u) hn'
  obtain ⟨h, hh, hp⟩ := hex
  refine ⟨hν, h, hh, hp, ?_⟩
  intro v hv
  exact lowest_eigen_proportional W ho hb hc hn S hclosed hTest hNeg hmin h v hh hv

end HotSpots.WeightedSobolev
