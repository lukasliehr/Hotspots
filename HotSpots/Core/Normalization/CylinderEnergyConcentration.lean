import HotSpots.Core.Normalization.FormEnergyConcentration
import HotSpots.Spectrum.Forms.CylinderMixedSpectrum

/-! The abstract energy concentration bound specialized once to a mixed cylinder. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixed_energy_concentration {γ : ℝ}
    (hgap : mixedValue hA ho hb hc hn W 0 + γ ≤ mixedValue hA ho hb hc hn W 1)
    (u : mixedSpace hA ho hb hc hn W) :
    γ * ‖scalarMap W u.val - Spectral.groundProjection (mixedSpectrum hA ho hb hc hn W).basis
      (scalarMap W u.val)‖ ^ 2 ≤ energy W u.val u.val - mixedValue hA ho hb hc hn W 0 * ‖scalarMap W u.val‖ ^ 2 := by
  let P : Type := mixedSpace hA ho hb hc hn W
  let J : P →L[ℝ] ScalarL2 W := mixedInclusion hA ho hb hc hn W
  let s : CompactSpectrum.OrderedData (Variational.resolvent (V := P) (H := ScalarL2 W) J) :=
    mixedSpectrum hA ho hb hc hn W
  have hi : Function.Injective J := mixed_inclusion_injective hA ho hb hc hn W
  have hgap' : Variational.formValue (V := P) (H := ScalarL2 W) J s 0 + γ ≤
      Variational.formValue (V := P) (H := ScalarL2 W) J s 1 := hgap
  have h := @Variational.energy_ground_concentration P (ScalarL2 W) _ _ _ _ _ _ J s hi γ hgap' u
  rw [mixed_variational_energy hA ho hb hc hn W u u] at h
  exact h

end HotSpots.Cylinder
