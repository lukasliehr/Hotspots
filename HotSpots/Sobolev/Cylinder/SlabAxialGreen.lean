import HotSpots.Sobolev.Cylinder.SlabFiberGreen
import HotSpots.Sobolev.Cylinder.SlabIntegration

/-! The axial weak identity with the two actual trace boundary terms. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Cylinder

theorem boundary_test_memLp {n : ℕ} {B : Set (Space n)} (hb : Bornology.IsBounded B)
    {φ : Space (n + 1) → ℝ} (hφ : Continuous φ) (hcompact : HasCompactSupport φ) (s : ℝ) :
    MemLp (fun y => φ (point n (s, y))) 2 (volume.restrict B) := by
  let : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hφ
  apply MemLp.of_bound
    ((hφ.comp ((point n).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable) C
  exact Eventually.of_forall fun y => hC (point n (s, y))

theorem slab_fiber_green_test {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (u : Sobolev.graph (slab a b B)) {φ : Space (n + 1) → ℝ} (hφ1 : ContDiff ℝ 1 φ) : (fun y => ∫ x in Ioo a b,
      axial n (Sobolev.gradientMap (slab a b B) u (point n (x, y))) * φ (point n (x, y))) =ᵐ[volume.restrict B]
      (fun y => slabTrace hab ho hb hc hn true u y * φ (point n (b, y)) -
        slabTrace hab ho hb hc hn false u y * φ (point n (a, y)) -
        ∫ x in Ioo a b, Sobolev.scalarMap (slab a b B) u (point n (x, y)) * fderiv ℝ φ (point n (x, y)) (axis n)) := by
  filter_upwards [slabTrace_all_fiber_green hab ho hb hc hn u] with y hy
  have h := hy (fun s => φ (point n (s, y))) (section_contDiff hφ1 y)
  have hd (s : ℝ) : deriv (fun t => φ (point n (t, y))) s = fderiv ℝ φ (point n (s, y)) (axis n) := by
    rw [(section_hasDerivAt hφ1 y s).deriv, ← inner_axis, inner_gradient_left]
  simpa only [hd] using h

theorem integrate_slab_fiber_identity {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    {F G : Space (n + 1) → ℝ} {l r : Space n → ℝ}
    (hF : IntegrableOn F (slab a b B)) (hG : IntegrableOn G (slab a b B))
    (hl : IntegrableOn l B) (hr : IntegrableOn r B)
    (he : (fun y => ∫ x in Ioo a b, F (point n (x, y))) =ᵐ[volume.restrict B]
      (fun y => r y - l y - ∫ x in Ioo a b, G (point n (x, y)))) :
    (∫ z in slab a b B, F z) = (∫ y in B, r y) - (∫ y in B, l y) - ∫ z in slab a b B, G z := by
  rw [slab_integral_fibers hF, integral_congr_ae he,
    integral_sub (f := fun y => r y - l y) (g := fun y => ∫ x in Ioo a b, G (point n (x, y)))
      (hr.sub hl) (slab_fiber_integral_integrable hG),
    integral_sub hr hl, ← slab_integral_fibers hG]

theorem slab_axial_green {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (u : Sobolev.graph (slab a b B)) {φ : Space (n + 1) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    (∫ z in slab a b B, axial n (Sobolev.gradientMap (slab a b B) u z) * φ z) =
      (∫ y in B, slabTrace hab ho hb hc hn true u y * φ (point n (b, y))) -
      (∫ y in B, slabTrace hab ho hb hc hn false u y * φ (point n (a, y))) -
      ∫ z in slab a b B, Sobolev.scalarMap (slab a b B) u z * fderiv ℝ φ z (axis n) := by
  apply integrate_slab_fiber_identity
  · exact ((axial n).comp_memLp' (Lp.memLp (Sobolev.gradientMap (slab a b B) u))).integrable_mul
      (test_memLp hφ hcompact)
  · exact (Lp.memLp (Sobolev.scalarMap (slab a b B) u)).integrable_mul
      (test_fderiv_memLp hφ hcompact (axis n))
  · exact (Lp.memLp (slabTrace hab ho hb hc hn false u)).integrable_mul
      (boundary_test_memLp hb hφ.continuous hcompact a)
  · exact (Lp.memLp (slabTrace hab ho hb hc hn true u)).integrable_mul
      (boundary_test_memLp hb hφ.continuous hcompact b)
  · exact slab_fiber_green_test hab ho hb hc hn u (hφ.of_le (by simp))

theorem slab_axial_green_weak {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (slab a b B) f G) {φ : Space (n + 1) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    (∫ z in slab a b B, axial n (G z) * φ z) =
      (∫ y in B, slabTrace hab ho hb hc hn true (Sobolev.ofHasH1Gradient hf) y * φ (point n (b, y))) -
      (∫ y in B, slabTrace hab ho hb hc hn false (Sobolev.ofHasH1Gradient hf) y * φ (point n (a, y))) -
      ∫ z in slab a b B, f z * fderiv ℝ φ z (axis n) := by
  have hleft : (∫ z in slab a b B, axial n (G z) * φ z) =
      ∫ z in slab a b B, axial n (Sobolev.gradientMap (slab a b B) (Sobolev.ofHasH1Gradient hf) z) * φ z :=
    (integral_congr_ae (((Sobolev.gradient_ofHasH1Gradient hf).fun_comp (axial n)).mul EventuallyEq.rfl)).symm
  have hright : (∫ z in slab a b B, Sobolev.scalarMap (slab a b B) (Sobolev.ofHasH1Gradient hf) z * fderiv ℝ φ z (axis n)) =
      ∫ z in slab a b B, f z * fderiv ℝ φ z (axis n) :=
    integral_congr_ae ((Sobolev.scalar_ofHasH1Gradient hf).mul EventuallyEq.rfl)
  rw [hleft, slab_axial_green hab ho hb hc hn (Sobolev.ofHasH1Gradient hf) hφ hcompact, hright]

end HotSpots.Cylinder
