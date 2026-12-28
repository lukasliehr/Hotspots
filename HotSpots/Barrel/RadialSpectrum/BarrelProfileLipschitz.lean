import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalMeanLipschitz
import HotSpots.Barrel.RadialSpectrum.FiberwiseScalingLipschitz
import HotSpots.Sobolev.Cylinder.SlabIntegration

/-! Smooth ambient profiles are Lipschitz on the actual profile cylinder.
This supplies weak derivatives via the established Lipschitz calculus. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Barrel

theorem smoothProfile_lipschitzOn {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    {R : Space k → ℝ} {a C L : ℝ≥0} (hR : LipschitzOnWith a R D)
    (hb : ∀ x ∈ D, ‖R x‖ ≤ (C : ℝ)) {f : Space (k + p) → ℝ} (hf : LipschitzWith L f) :
    LipschitzOnWith ((L * 2) * (1 + C + a)) (smoothProfile f R) (D ×ˢ Icc (0 : ℝ) 1) := by
  have h := (physicalMean_lipschitz hp hf).comp_lipschitzOnWith (MeasureTransport.fiberScale_lipschitzOn hR hb)
  exact h

def profileCoordinates (k : ℕ) : Space (k + 1) ≃L[ℝ] Space k × ℝ :=
  (Cylinder.coordinate k).trans (ContinuousLinearEquiv.prodComm ℝ ℝ (Space k))

def smoothProfileEuclidean {k p : ℕ} (f : Space (k + p) → ℝ) (R : Space k → ℝ)
    (z : Space (k + 1)) : ℝ := smoothProfile f R (profileCoordinates k z)

theorem profileCoordinates_mem {k : ℕ} {D : Set (Space k)} {z : Space (k + 1)}
    (hz : z ∈ Cylinder.domain 1 D) : profileCoordinates k z ∈ D ×ˢ Icc (0 : ℝ) 1 :=
  ⟨hz.2, hz.1.1.le, hz.1.2.le⟩

theorem smoothProfileEuclidean_lipschitzOn {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    {R : Space k → ℝ} {a C L : ℝ≥0} (hR : LipschitzOnWith a R D)
    (hb : ∀ x ∈ D, ‖R x‖ ≤ (C : ℝ)) {f : Space (k + p) → ℝ} (hf : LipschitzWith L f) :
    LipschitzOnWith (((L * 2) * (1 + C + a)) * ‖(profileCoordinates k).toContinuousLinearMap‖₊)
      (smoothProfileEuclidean f R) (Cylinder.domain 1 D) := by
  exact (smoothProfile_lipschitzOn hp hR hb hf).comp
    (profileCoordinates k).lipschitz.lipschitzOnWith (fun _ hz => profileCoordinates_mem hz)

theorem smoothProfileEuclidean_hasH1Gradient {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) (hD : Bornology.IsBounded D)
    {R : Space k → ℝ} {a C L : ℝ≥0} (hR : LipschitzOnWith a R D)
    (hb : ∀ x ∈ D, ‖R x‖ ≤ (C : ℝ)) {f : Space (k + p) → ℝ} (hf : LipschitzWith L f) :
    HasH1Gradient (Cylinder.domain 1 D) (smoothProfileEuclidean f R) (gradient (smoothProfileEuclidean f R)) :=
  LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded (Cylinder.domain_open ho)
    (Cylinder.domain_bounded hD) (smoothProfileEuclidean_lipschitzOn hp hR hb hf)

end HotSpots.Barrel
