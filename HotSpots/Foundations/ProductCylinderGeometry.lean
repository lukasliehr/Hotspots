import HotSpots.Foundations.BarrelL2Components
import HotSpots.Foundations.ClassicalH1Gradient

/-! Arbitrary-dimensional Euclidean product cylinders in the original
block coordinates, including exact measures and smooth base gradients. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots.ProductCylinder
open Barrel
variable {k p : ℕ}

def domain (D : Set (Space k)) (B : Set (Space p)) : Set (Space (k + p)) :=
  coordinates k p ⁻¹' (D ×ˢ B)

abbrev point (k p : ℕ) : (Space k × Space p) ≃L[ℝ] Space (k + p) :=
  (coordinates k p).symm

theorem domain_open {D : Set (Space k)} {B : Set (Space p)}
    (ho : IsOpen D) (hB : IsOpen B) : IsOpen (domain D B) :=
  (ho.prod hB).preimage (coordinates k p).continuous

theorem domain_convex {D : Set (Space k)} {B : Set (Space p)}
    (hc : Convex ℝ D) (hB : Convex ℝ B) : Convex ℝ (domain D B) :=
  (hc.prod hB).linear_preimage (coordinates k p).toLinearMap

theorem domain_nonempty {D : Set (Space k)} {B : Set (Space p)}
    (hn : D.Nonempty) (hB : B.Nonempty) : (domain D B).Nonempty := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨w, hw⟩ := hB
  refine ⟨point k p (x,w), ?_⟩
  simpa only [domain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply, mem_prod] using And.intro hx hw

theorem domain_bounded {D : Set (Space k)} {B : Set (Space p)}
    (hb : Bornology.IsBounded D) (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (domain D B) := by
  have he : domain D B = point k p '' (D ×ˢ B) := by
    ext z
    constructor
    · intro hz
      exact ⟨coordinates k p z, hz, (coordinates k p).symm_apply_apply z⟩
    · rintro ⟨q, hq, rfl⟩
      simpa only [domain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hq
  rw [he]
  exact (point k p).lipschitz.isBounded_image (hb.prod hB)

theorem coordinates_restrict (D : Set (Space k)) (B : Set (Space p)) :
    MeasurePreserving (coordinates k p) (volume.restrict (domain D B))
      ((volume.restrict D).prod (volume.restrict B)) := by
  refine ⟨(coordinates k p).continuous.measurable, ?_⟩
  have h := (coordinates k p).toHomeomorph.toMeasurableEquiv.restrict_map volume (D ×ˢ B)
  change (Measure.map (coordinates k p) volume).restrict (D ×ˢ B) =
    Measure.map (coordinates k p) (volume.restrict (domain D B)) at h
  rw [← h, (Barrel.coordinates_preserving k p).map_eq]
  exact (Measure.prod_restrict (μ := volume) (ν := volume) D B).symm

theorem point_restrict (D : Set (Space k)) (B : Set (Space p)) :
    MeasurePreserving (point k p) ((volume.restrict D).prod (volume.restrict B))
      (volume.restrict (domain D B)) := by
  have h := (coordinates k p).toHomeomorph.toMeasurableEquiv.measurePreserving_symm
    (volume.restrict (domain D B))
  change MeasurePreserving (point k p)
    (Measure.map (coordinates k p) (volume.restrict (domain D B))) _ at h
  rwa [(coordinates_restrict D B).map_eq] at h

theorem point_eq (x : Space k) (w : Space p) :
    point k p (x,w) = baseInclusion k p x + fiberInclusion k p w := by
  apply (coordinates k p).injective
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_add,
    baseInclusion_coordinates, fiberInclusion_coordinates]
  simp

theorem base_section_gradient {f : Space (k + p) → ℝ} (hf : Differentiable ℝ f)
    (w : Space p) (x : Space k) :
    gradient (fun y => f (point k p (y,w))) x = baseMap k p (gradient f (point k p (x,w))) := by
  have hp : HasFDerivAt (fun y => point k p (y,w)) (baseInclusion k p) x := by
    simp_rw [point_eq]
    simpa only [add_zero] using (baseInclusion k p).hasFDerivAt.add_const (fiberInclusion k p w)
  have hd := (hf (point k p (x,w))).hasFDerivAt.comp x hp
  change HasFDerivAt (fun y => f (point k p (y,w))) _ x at hd
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hd.fderiv]
  change (fderiv ℝ f (point k p (x,w))) (baseInclusion k p v) = _
  rw [← inner_gradient_left, real_inner_comm, baseInclusion_inner, real_inner_comm]

theorem base_section_weak_pair {D : Set (Space k)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f) (w : Space p) :
    HasH1Gradient D (fun x => f (point k p (x,w)))
      (fun x => baseMap k p (gradient f (point k p (x,w)))) := by
  have hc : ContDiff ℝ 1 (fun x => f (point k p (x,w))) :=
    hf.comp ((point k p).contDiff.comp (contDiff_id.prodMk contDiff_const))
  have h := bounded_contDiff_hasH1Gradient ho hb hc
  have he : gradient (fun x => f (point k p (x,w))) =
      (fun x => baseMap k p (gradient f (point k p (x,w)))) :=
    funext fun x => base_section_gradient (hf.differentiable (by simp)) w x
  rwa [he] at h

end HotSpots.ProductCylinder
