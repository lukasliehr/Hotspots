import HotSpots.Barrel.RadialSpectrum.CylinderProductTest
import HotSpots.Barrel.RadialSpectrum.BarrelProfileSlabIntegral

/-! Local weak profile derivatives admit the exact beta-weighted base
test identity. The lower radial endpoint is removed by integrability. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Barrel

theorem profileGradient_transverse {k : ℕ} (A : Space k × ℝ → Space k) (B : Space k × ℝ → ℝ)
    (z : Space (k + 1)) : Cylinder.transverse k (profileGradient A B z) = A (profileCoordinates k z) := by
  change (Cylinder.coordinate k (Cylinder.point k (B (profileCoordinates k z), A (profileCoordinates k z)))).2 = _
  rw [Cylinder.coordinate_point]

theorem profile_weak_test_truncated {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {ε : ℝ} (hε : 0 ≤ ε)
    {g B : Space k × ℝ → ℝ} {A : Space k × ℝ → Space k}
    (hg : HasH1Gradient (Cylinder.slab ε 1 D) (fun z => g (profileCoordinates k z)) (profileGradient A B))
    {ψ : Space k → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ D) (v : Space k) :
    (∫ q, g q * fderiv ℝ ψ q.1 v ∂(volume.restrict D).prod ((beta p).restrict (Ioo ε 1))) =
      -(∫ q, inner ℝ (A q) v * ψ q.1 ∂(volume.restrict D).prod ((beta p).restrict (Ioo ε 1))) := by
  have h := Cylinder.weak_product_test ho hb hε hg hψ
    (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => (p : ℝ) * s ^ (p - 1))) hs v
  rw [profile_slab_integral hp D hε, profile_slab_integral hp D hε]
  simp only [profileGradient_transverse] at h
  convert h using 1
  · apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change (p : ℝ) * (Cylinder.axial k z) ^ (p - 1) *
        (g (profileCoordinates k z) * fderiv ℝ ψ (Cylinder.transverse k z) v) = _
      ring
  · congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change (p : ℝ) * (Cylinder.axial k z) ^ (p - 1) *
        (inner ℝ (A (profileCoordinates k z)) v * ψ (Cylinder.transverse k z)) = _
      ring

theorem profile_weak_test {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {g B : Space k × ℝ → ℝ} {A : Space k × ℝ → Space k}
    (hg : ∀ ε > 0, HasH1Gradient (Cylinder.slab ε 1 D) (fun z => g (profileCoordinates k z)) (profileGradient A B))
    {ψ : Space k → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ D) (v : Space k)
    (hleft : Integrable (fun q => g q * fderiv ℝ ψ q.1 v) ((volume.restrict D).prod (beta p)))
    (hright : Integrable (fun q => inner ℝ (A q) v * ψ q.1) ((volume.restrict D).prod (beta p))) :
    (∫ q, g q * fderiv ℝ ψ q.1 v ∂(volume.restrict D).prod (beta p)) =
      -(∫ q, inner ℝ (A q) v * ψ q.1 ∂(volume.restrict D).prod (beta p)) := by
  have hl := profile_slab_integral_tendsto (volume.restrict D) hp hleft
  have hr := (profile_slab_integral_tendsto (volume.restrict D) hp hright).neg
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Eventually.of_forall fun j => (profile_weak_test_truncated hp ho hb
    (RealLine.endpointSequence_pos (by norm_num : (0 : ℝ) < 1) j).le
    (hg _ (RealLine.endpointSequence_pos (by norm_num : (0 : ℝ) < 1) j)) hψ hs v).symm

end HotSpots.Barrel
