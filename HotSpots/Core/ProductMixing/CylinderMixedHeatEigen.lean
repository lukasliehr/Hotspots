import HotSpots.Spectrum.Forms.CylinderMixedSpectrum

/-! The generic heat action on an eigenfunction of the actual mixed cylinder
form.  Keeping this specialization next to the cylinder heat definition avoids
re-elaborating the full product-cylinder type when the theorem is used. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped NNReal

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixedHeat_eigenfunction (t : ℝ≥0) {ν : ℝ}
    {u : mixedSpace hA ho hb hc hn W}
    (hu : Variational.IsEigenfunction (mixedInclusion hA ho hb hc hn W) ν u) :
    mixedHeat hA ho hb hc hn W t (mixedInclusion hA ho hb hc hn W u) =
      Spectral.heatFactor ν t • mixedInclusion hA ho hb hc hn W u := by
  unfold mixedHeat
  apply Variational.heatOperator_eigenvector
  exact hu

end HotSpots.Cylinder
