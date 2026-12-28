import HotSpots.Core.Normalization.CylinderEnergyConcentration

/-! The ground projection formula specialized to a mixed cylinder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixed_groundProjection_formula
    (hgap : mixedValue hA ho hb hc hn W 0 < mixedValue hA ho hb hc hn W 1)
    {g : mixedSpace hA ho hb hc hn W}
    (hg : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0) g) (f : ScalarL2 W) :
    Spectral.groundProjection (mixedSpectrum hA ho hb hc hn W).basis f =
      (inner ℝ f (scalarMap W g.val) / ‖scalarMap W g.val‖ ^ 2) • scalarMap W g.val := by
  let P : Type := mixedSpace hA ho hb hc hn W
  let J : P →L[ℝ] ScalarL2 W := mixedInclusion hA ho hb hc hn W
  let s : CompactSpectrum.OrderedData (Variational.resolvent (V := P) (H := ScalarL2 W) J) :=
    mixedSpectrum hA ho hb hc hn W
  have hgap' : Variational.formValue (V := P) (H := ScalarL2 W) J s 0 <
      Variational.formValue (V := P) (H := ScalarL2 W) J s 1 := hgap
  have hh := @Variational.groundProjection_formula P (ScalarL2 W)
    (inferInstance : NormedAddCommGroup P) (inferInstance : InnerProductSpace ℝ P)
    (inferInstance : CompleteSpace P) (inferInstance : NormedAddCommGroup (ScalarL2 W))
    (inferInstance : InnerProductSpace ℝ (ScalarL2 W)) (inferInstance : CompleteSpace (ScalarL2 W))
    J s hgap' g hg f
  exact hh

end HotSpots.Cylinder
