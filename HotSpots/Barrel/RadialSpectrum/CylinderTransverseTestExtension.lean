import HotSpots.Sobolev.Cylinder.SlabTransverseTest
import HotSpots.Core.SpectralGap.CylinderTransverseDerivative

/-! On a bounded cylinder, a smooth transversely supported test can be
made compact without changing any value or derivative in the cylinder. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace HotSpots.Cylinder

theorem compact_transverse_extension {k : ℕ} {D : Set (Space k)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {H : Space (k + 1) → ℝ} (hH : ContDiff ℝ ∞ H)
    (hs : ∀ z ∈ tsupport H, (coordinate k z).2 ∈ D) :
    ∃ φ : Space (k + 1) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z ∈ tsupport φ, (coordinate k z).2 ∈ D) ∧
      (∀ z ∈ domain 1 D, φ z = H z) ∧
      (∀ z ∈ domain 1 D, fderiv ℝ φ z = fderiv ℝ H z) := by
  obtain ⟨r, hr, hball⟩ := (domain_bounded (A := (1 : ℝ)) hb).exists_pos_norm_lt
  let η : ContDiffBump (0 : Space (k + 1)) := ⟨r, r + 1, hr, by linarith⟩
  have he : ∀ z ∈ domain 1 D, (η : Space (k + 1) → ℝ) z * H z = H z := by
    intro z hz
    have hz' : z ∈ closedBall (0 : Space (k + 1)) r := by
      simpa only [mem_closedBall, dist_zero_right] using (hball z hz).le
    rw [η.one_of_mem_closedBall hz', one_mul]
  refine ⟨(η : Space (k + 1) → ℝ) * H, η.contDiff.mul hH, η.hasCompactSupport.mul_right,
    fun z hz => hs z (tsupport_mul_subset_right hz), he, ?_⟩
  intro z hz
  have hz' : ((η : Space (k + 1) → ℝ) * H) =ᶠ[𝓝 z] H :=
    (domain_open ho).eventually_mem hz |>.mono fun y hy => he y hy
  exact hz'.fderiv_eq

theorem slab_transverse_test_smooth {k : ℕ} {D : Set (Space k)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {ε : ℝ} (hε : 0 ≤ ε)
    {f : Space (k + 1) → ℝ} {G : Space (k + 1) → Space (k + 1)}
    (hf : HasH1Gradient (slab ε 1 D) f G) {H : Space (k + 1) → ℝ} (hH : ContDiff ℝ ∞ H)
    (hs : ∀ z ∈ tsupport H, (coordinate k z).2 ∈ D) (v : Space (k + 1)) (hv : axial k v = 0) :
    (∫ z in slab ε 1 D, f z * fderiv ℝ H z v) = -(∫ z in slab ε 1 D, inner ℝ (G z) v * H z) := by
  obtain ⟨φ, hφ, hcφ, hsφ, he, hd⟩ := compact_transverse_extension ho hb hH hs
  have h := slab_transverse_test ho hf hφ hcφ hsφ v hv
  have hsub : slab ε 1 D ⊆ domain 1 D := slab_mono hε le_rfl
  have hleft : (∫ z in slab ε 1 D, f z * fderiv ℝ φ z v) = ∫ z in slab ε 1 D, f z * fderiv ℝ H z v := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (slab_open ho).measurableSet] with z hz
    rw [hd z (hsub hz)]
  have hright : (∫ z in slab ε 1 D, inner ℝ (G z) v * φ z) = ∫ z in slab ε 1 D, inner ℝ (G z) v * H z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (slab_open ho).measurableSet] with z hz
    rw [he z (hsub hz)]
  rwa [hleft, hright] at h

end HotSpots.Cylinder
