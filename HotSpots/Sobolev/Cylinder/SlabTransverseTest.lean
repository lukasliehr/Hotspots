import HotSpots.Sobolev.Cylinder.AxialCutoff

/-! Transverse weak tests may touch the axial faces. Smooth axial cutoffs
have zero transverse derivative; dominated convergence removes the cutoffs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HotSpots.Cylinder

theorem axialCutoff_integral_tendsto {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) {F : Space (n + 1) → ℝ} (hF : IntegrableOn F (slab a b B)) :
    Tendsto (fun j : ℕ => ∫ z in slab a b B, axialCutoff n a b ((j : ℝ) + 1) z * F z)
      atTop (𝓝 (∫ z in slab a b B, F z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
  · intro j
    exact (axialCutoff_contDiff n a b ((j : ℝ) + 1)).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · exact hF.norm
  · intro j
    filter_upwards [] with z
    rw [norm_mul, axialCutoff, Real.norm_eq_abs, abs_of_nonneg (cutoffProfile_nonneg a b ((j : ℝ) + 1) (axial n z))]
    exact (mul_le_mul_of_nonneg_right (cutoffProfile_le_one a b ((j : ℝ) + 1) (axial n z))
      (norm_nonneg (F z))).trans_eq (one_mul _)
  · filter_upwards [ae_restrict_mem (slab_open ho).measurableSet] with z hz
    have hz' : axial n z ∈ Ioo a b := hz.1
    simpa only [axialCutoff, one_mul] using (cutoffProfile_tendsto_one hz').mul (tendsto_const_nhds (x := F z))

theorem axialCutoff_mul_transverse {n : ℕ} (a b r : ℝ) {φ : Space (n + 1) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z v : Space (n + 1)) (hv : axial n v = 0) :
    fderiv ℝ (axialCutoff n a b r * φ) z v = axialCutoff n a b r z * fderiv ℝ φ z v := by
  rw [fderiv_mul ((axialCutoff_contDiff n a b r).differentiable (by simp)).differentiableAt
    (hφ.differentiable (by simp)).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul,
    axialCutoff_transverse a b r z v hv, mul_zero, add_zero]

theorem slab_transverse_test {n : ℕ} {a b : ℝ} {B : Set (Space n)} (ho : IsOpen B)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (slab a b B) f G) {φ : Space (n + 1) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hs : ∀ z ∈ tsupport φ, (coordinate n z).2 ∈ B) (v : Space (n + 1)) (hv : axial n v = 0) :
    (∫ z in slab a b B, f z * fderiv ℝ φ z v) = -(∫ z in slab a b B, inner ℝ (G z) v * φ z) := by
  have hleft : IntegrableOn (fun z => f z * fderiv ℝ φ z v) (slab a b B) :=
    hf.1.integrable_mul (test_fderiv_memLp hφ hcompact v)
  have hright : IntegrableOn (fun z => inner ℝ (G z) v * φ z) (slab a b B) :=
    (hf.2.1.inner_const v).integrable_mul (test_memLp hφ hcompact)
  have he (j : ℕ) :
      (∫ z in slab a b B, axialCutoff n a b ((j : ℝ) + 1) z * (f z * fderiv ℝ φ z v)) =
      -(∫ z in slab a b B, axialCutoff n a b ((j : ℝ) + 1) z * (inner ℝ (G z) v * φ z)) := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have h := hf.2.2 (axialCutoff n a b ((j : ℝ) + 1) * φ)
      ((axialCutoff_contDiff n a b ((j : ℝ) + 1)).mul hφ) hcompact.mul_left
      (axialCutoff_test_support hj hs) v
    simpa only [axialCutoff_mul_transverse a b ((j : ℝ) + 1) hφ _ v hv, Pi.mul_apply,
      mul_left_comm, mul_assoc] using h
  have hl := axialCutoff_integral_tendsto ho hleft
  have hr := (axialCutoff_integral_tendsto ho hright).neg
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall he)) hr

end HotSpots.Cylinder
