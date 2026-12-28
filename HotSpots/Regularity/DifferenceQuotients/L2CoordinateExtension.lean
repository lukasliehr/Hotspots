import HotSpots.Heat.Approximation.L2CoordinateBasis
import HotSpots.Heat.Approximation.L2RestrictionOperators

/-! Coordinate projection commutes with scalar/vector zero extension. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Coordinates
variable {α E I : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
  (e : OrthonormalBasis I ℝ E) {D : Set α}

theorem coordinate_extend (hD : MeasurableSet D) (a : I) (G : Lp E 2 (μ.restrict D)) :
    coordinate μ e a (L2Restriction.extend hD rfl G) =
      L2Restriction.extend hD rfl (coordinate (μ.restrict D) e a G) := by
  have ha : ∀ᵐ x ∂μ, x ∈ D → coordinate (μ.restrict D) e a G x = inner ℝ (e a) (G x) :=
    (ae_restrict_iff' hD).mp (coordinate_ae (μ.restrict D) e a G)
  apply Lp.ext
  filter_upwards [coordinate_ae μ e a (L2Restriction.extend hD rfl G),
    L2Restriction.extend_ae hD rfl G,
    L2Restriction.extend_ae hD rfl (coordinate (μ.restrict D) e a G), ha] with x hx hG hg ha
  rw [hx, hG, hg]
  by_cases hm : x ∈ D
  · simp only [indicator_of_mem hm, ha hm]
  · simp only [indicator_of_notMem hm, inner_zero_right]

end HotSpots.L2Coordinates
