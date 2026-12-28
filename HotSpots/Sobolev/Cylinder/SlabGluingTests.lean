import HotSpots.Sobolev.Cylinder.SlabMeasureSplit
import HotSpots.Sobolev.Cylinder.SlabTransverseTest
import HotSpots.Sobolev.Cylinder.SlabAxialGreen

/-! Matching interface traces cancel the axial defect. The transverse
defects vanish separately on both halves. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
  (hfL : HasH1Gradient (slab a c B) f G) (hfR : HasH1Gradient (slab c b B) f G)

include hac hcb hfL hfR in
theorem slab_test_split {φ : Space (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) (v : Space (n + 1)) :
    (∫ z in slab a b B, f z * fderiv ℝ φ z v) + (∫ z in slab a b B, inner ℝ (G z) v * φ z) =
      ((∫ z in slab a c B, f z * fderiv ℝ φ z v) + (∫ z in slab a c B, inner ℝ (G z) v * φ z)) +
      ((∫ z in slab c b B, f z * fderiv ℝ φ z v) + (∫ z in slab c b B, inner ℝ (G z) v * φ z)) := by
  rw [slab_integral_split hac.le hcb.le (f := fun z => f z * fderiv ℝ φ z v)
      (hfL.1.integrable_mul (test_fderiv_memLp hφ hcompact v))
      (hfR.1.integrable_mul (test_fderiv_memLp hφ hcompact v)),
    slab_integral_split hac.le hcb.le (f := fun z => inner ℝ (G z) v * φ z)
      ((hfL.2.1.inner_const v).integrable_mul (test_memLp hφ hcompact))
      ((hfR.2.1.inner_const v).integrable_mul (test_memLp hφ hcompact))]
  ring

include hac hcb ho hfL hfR in
theorem slab_glued_transverse_test {φ : Space (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) (hs : tsupport φ ⊆ slab a b B)
    (v : Space (n + 1)) (hv : axial n v = 0) :
    (∫ z in slab a b B, f z * fderiv ℝ φ z v) = -(∫ z in slab a b B, inner ℝ (G z) v * φ z) := by
  have htrans : ∀ z ∈ tsupport φ, (coordinate n z).2 ∈ B := fun z hz => (hs hz).2
  have hl := slab_transverse_test ho hfL hφ hcompact htrans v hv
  have hr := slab_transverse_test ho hfR hφ hcompact htrans v hv
  have he := slab_test_split hac hcb hfL hfR hφ hcompact v
  linarith only [hl, hr, he]

theorem slab_supported_endpoint_zero {φ : Space (n + 1) → ℝ}
    (hs : tsupport φ ⊆ slab a b B) (y : Space n) :
    φ (point n (a, y)) = 0 ∧ φ (point n (b, y)) = 0 := by
  constructor
  · apply image_eq_zero_of_notMem_tsupport
    intro hx
    have h := hs hx
    change coordinate n (point n (a, y)) ∈ Ioo a b ×ˢ B at h
    rw [coordinate_point] at h
    exact (lt_irrefl a) h.1.1
  · apply image_eq_zero_of_notMem_tsupport
    intro hx
    have h := hs hx
    change coordinate n (point n (b, y)) ∈ Ioo a b ×ˢ B at h
    rw [coordinate_point] at h
    exact (lt_irrefl b) h.1.2

theorem slab_glued_axial_test
    (ht : slabTrace hac ho hb hc hn true (Sobolev.ofHasH1Gradient hfL) =
      slabTrace hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hfR))
    {φ : Space (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hs : tsupport φ ⊆ slab a b B) :
    (∫ z in slab a b B, f z * fderiv ℝ φ z (axis n)) = -(∫ z in slab a b B, inner ℝ (G z) (axis n) * φ z) := by
  have hl := slab_axial_green_weak hac ho hb hc hn hfL hφ hcompact
  have hr := slab_axial_green_weak hcb ho hb hc hn hfR hφ hcompact
  have ha (y : Space n) : φ (point n (a, y)) = 0 := (slab_supported_endpoint_zero hs y).1
  have hb' (y : Space n) : φ (point n (b, y)) = 0 := (slab_supported_endpoint_zero hs y).2
  simp only [ha, mul_zero, integral_zero, sub_zero] at hl
  simp only [hb', mul_zero, integral_zero, zero_sub] at hr
  have htrace := congrArg (fun q : Lp ℝ 2 (volume.restrict B) => ∫ y in B, q y * φ (point n (c, y))) ht
  have he := slab_test_split hac hcb hfL hfR hφ hcompact (axis n)
  simp only [inner_axis] at he ⊢
  linarith only [hl, hr, htrace, he]

end HotSpots.Cylinder
