import HotSpots.Barrel.RadialSpectrum.BarrelProfileChainRule
import HotSpots.Barrel.RadialSpectrum.BarrelProfileLipschitz
import HotSpots.Core.SpectralGap.CylinderTransverseDerivative

/-! Rademacher's exceptional set stays null in profile coordinates.
Consequently the computed A and B are the actual weak partial derivatives
of each smooth ambient profile, throughout the open profile cylinder. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Barrel

def profileGradient {k : ℕ} (A : Space k × ℝ → Space k) (B : Space k × ℝ → ℝ)
    (z : Space (k + 1)) : Space (k + 1) :=
  Cylinder.point k (B (profileCoordinates k z), A (profileCoordinates k z))

theorem profileGradient_inner {k : ℕ} (A : Space k × ℝ → Space k) (B : Space k × ℝ → ℝ)
    (z v : Space (k + 1)) :
    inner ℝ (profileGradient A B z) v = inner ℝ (A (profileCoordinates k z)) (profileCoordinates k v).1 +
      B (profileCoordinates k z) * (profileCoordinates k v).2 := by
  change inner ℝ (Cylinder.point k (B (profileCoordinates k z), A (profileCoordinates k z))) v =
    inner ℝ (A (profileCoordinates k z)) (Cylinder.coordinate k v).2 + B (profileCoordinates k z) * v 0
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    Cylinder.point_head, Cylinder.point_tail, Cylinder.coordinate_tail, star_trivial]
  ring

theorem smoothProfileEuclidean_gradient {k p : ℕ} (hp : 0 < p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) {R : Space k → ℝ} {z : Space (k + 1)}
    (hR : DifferentiableAt ℝ R (profileCoordinates k z).1) :
    gradient (smoothProfileEuclidean f R) z = profileGradient (smoothProfileA f R) (smoothProfileB f R) z := by
  have hd := (smoothProfile_hasFDerivAt hp hf hR).comp z (profileCoordinates k).hasFDerivAt
  change HasFDerivAt (smoothProfileEuclidean f R) _ z at hd
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hd.fderiv, profileGradient_inner]
  rfl

theorem profile_ae_radius_differentiable {k : ℕ} {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} {L : ℝ≥0} (hR : LipschitzOnWith L R D) :
    ∀ᵐ z ∂volume.restrict (Cylinder.domain 1 D), DifferentiableAt ℝ R (profileCoordinates k z).1 := by
  have hb := LipschitzAnalysis.ae_differentiableAt_on ho hR
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := volume.restrict D)).ae hb
  exact (Cylinder.coordinate_restrict 1 D).quasiMeasurePreserving.ae hp

theorem smoothProfileEuclidean_gradient_ae {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) {R : Space k → ℝ} {L : ℝ≥0} (hR : LipschitzOnWith L R D)
    {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f) :
    gradient (smoothProfileEuclidean f R) =ᵐ[volume.restrict (Cylinder.domain 1 D)]
      profileGradient (smoothProfileA f R) (smoothProfileB f R) :=
  (profile_ae_radius_differentiable ho hR).mono fun _ hz => smoothProfileEuclidean_gradient hp hf hz

theorem smoothProfile_hasWeakPartials {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) (hD : Bornology.IsBounded D)
    {R : Space k → ℝ} {a C L : ℝ≥0} (hR : LipschitzOnWith a R D)
    (hb : ∀ x ∈ D, ‖R x‖ ≤ (C : ℝ)) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    HasH1Gradient (Cylinder.domain 1 D) (smoothProfileEuclidean f R)
      (profileGradient (smoothProfileA f R) (smoothProfileB f R)) :=
  (smoothProfileEuclidean_hasH1Gradient hp ho hD hR hb hL).congr
    Filter.EventuallyEq.rfl (smoothProfileEuclidean_gradient_ae hp ho hR hf)

end HotSpots.Barrel
