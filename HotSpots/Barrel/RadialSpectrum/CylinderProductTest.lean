import HotSpots.Barrel.RadialSpectrum.CylinderTransverseTestExtension

/-! Product tests have no derivative of the axial factor in a transverse
direction. The exact weak identity uses the original Euclidean gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HotSpots.Cylinder

def productTest {k : ℕ} (ψ : Space k → ℝ) (b : ℝ → ℝ) (z : Space (k + 1)) : ℝ :=
  ψ (transverse k z) * b (axial k z)

theorem productTest_contDiff {k : ℕ} {ψ : Space k → ℝ} {b : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (productTest ψ b) :=
  (hψ.comp (transverse k).contDiff).mul (hb.comp (axial k).contDiff)

theorem productTest_support {k : ℕ} {ψ : Space k → ℝ} (b : ℝ → ℝ) {D : Set (Space k)}
    (hψ : tsupport ψ ⊆ D) : ∀ z ∈ tsupport (productTest ψ b), (coordinate k z).2 ∈ D := by
  intro z hz
  exact hψ (tsupport_comp_subset_preimage ψ (transverse k).continuous (tsupport_mul_subset_left hz))

theorem transverse_lift (k : ℕ) (v : Space k) : transverse k (transverseLift k v) = v := by
  change (coordinate k (point k (0, v))).2 = v
  rw [coordinate_point]

theorem axial_transverseLift (k : ℕ) (v : Space k) : axial k (transverseLift k v) = 0 := by
  change (coordinate k (point k (0, v))).1 = 0
  rw [coordinate_point]

theorem productTest_transverse {k : ℕ} {ψ : Space k → ℝ} {b : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hb : ContDiff ℝ ∞ b) (z : Space (k + 1)) (v : Space k) :
    fderiv ℝ (productTest ψ b) z (transverseLift k v) =
      fderiv ℝ ψ (transverse k z) v * b (axial k z) := by
  have h₁ := ((hψ.differentiable (by simp)) (transverse k z)).hasFDerivAt.comp z (transverse k).hasFDerivAt
  have h₂ := ((hb.differentiable (by simp)) (axial k z)).hasFDerivAt.comp z (axial k).hasFDerivAt
  have hd := h₁.mul h₂
  change HasFDerivAt (productTest ψ b) _ z at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, axial_transverseLift, transverse_lift,
    map_zero, smul_eq_mul, zero_mul, mul_zero, zero_add, Function.comp_apply, mul_comm]

theorem weak_product_test {k : ℕ} {D : Set (Space k)} (ho : IsOpen D) (hbD : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 ≤ ε) {f : Space (k + 1) → ℝ} {G : Space (k + 1) → Space (k + 1)}
    (hf : HasH1Gradient (slab ε 1 D) f G) {ψ : Space k → ℝ} {b : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hb : ContDiff ℝ ∞ b) (hs : tsupport ψ ⊆ D) (v : Space k) :
    (∫ z in slab ε 1 D, f z * fderiv ℝ ψ (transverse k z) v * b (axial k z)) =
      -(∫ z in slab ε 1 D, inner ℝ (transverse k (G z)) v * ψ (transverse k z) * b (axial k z)) := by
  have h := slab_transverse_test_smooth ho hbD hε hf (productTest_contDiff hψ hb)
    (productTest_support b hs) (transverseLift k v) (axial_transverseLift k v)
  simpa only [productTest_transverse hψ hb, inner_transverseLift, productTest, mul_assoc] using h

end HotSpots.Cylinder
