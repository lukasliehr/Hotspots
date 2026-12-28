import HotSpots.Sobolev.Cylinder.CylinderSlices
import HotSpots.Sobolev.Interval.IntervalTraces
import HotSpots.Sobolev.Cylinder.SobolevNormFormula

/-! Actual interval graph elements for cylinder sections, with the precise
integrated graph norm identity and its bound by the full cylinder graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

def sliceGraph (A : ℝ) (f : Space (n + 1) → ℝ) (G : Space (n + 1) → Space (n + 1))
    (y : Space n) : Sobolev.graph (Interval.domain A) := by
  classical
  exact if h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y)))) then
    Sobolev.ofHasH1Gradient (RealLine.weakDerivative_iff_gradient.mp h)
  else 0

theorem sliceGraph_eq {A : ℝ} {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    {y : Space n} (h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    sliceGraph A f G y = Sobolev.ofHasH1Gradient (RealLine.weakDerivative_iff_gradient.mp h) :=
  dif_pos h

theorem sliceGraph_norm_sq {A : ℝ} {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    {y : Space n} (h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    ‖sliceGraph A f G y‖ ^ 2 = (∫ x in Ioo 0 A, ‖f (point n (x, y))‖ ^ 2) +
      (∫ x in Ioo 0 A, ‖axial n (G (point n (x, y)))‖ ^ 2) := by
  rw [sliceGraph_eq h]
  change ‖(Sobolev.ofHasH1Gradient (RealLine.weakDerivative_iff_gradient.mp h) :
    Sobolev.graph (RealLine.coordinate ⁻¹' Ioo 0 A))‖ ^ 2 = _
  rw [Sobolev.norm_ofHasH1Gradient_sq]
  simp only [Function.comp_def, RealLine.norm_point]
  rw [RealLine.integral_coordinate (Ioo 0 A) (fun x => ‖f (point n (x, y))‖ ^ 2),
    RealLine.integral_coordinate (Ioo 0 A) (fun x => ‖axial n (G (point n (x, y)))‖ ^ 2)]

theorem sliceGraph_scalar_ae {A : ℝ} {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    {y : Space n} (h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    Interval.scalar (sliceGraph A f G y) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun x => f (point n (x, y))) := by
  rw [sliceGraph_eq h]
  have he := (RealLine.point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (Sobolev.scalar_ofHasH1Gradient (RealLine.weakDerivative_iff_gradient.mp h))
  simp only [Function.comp_def, RealLine.coordinate_point] at he
  convert he using 1
  rfl

theorem sliceGraph_representative_ae {A : ℝ} (hA : 0 < A)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} {y : Space n}
    (h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    Interval.representative hA (sliceGraph A f G y) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun x => f (point n (x, y))) :=
  (Interval.representative_ae hA _).trans (sliceGraph_scalar_ae h)

theorem sliceGraph_derivative_ae {A : ℝ} {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    {y : Space n} (h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    Interval.derivative (sliceGraph A f G y) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun x => axial n (G (point n (x, y)))) := by
  rw [sliceGraph_eq h]
  have he := (RealLine.point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (Sobolev.gradient_ofHasH1Gradient (RealLine.weakDerivative_iff_gradient.mp h))
  have hh := he.mono fun _ hx => congrArg RealLine.coordinate hx
  simp only [Function.comp_def, RealLine.coordinate_point] at hh
  convert hh using 1
  rfl

theorem sliceGraph_representative_hasDerivAt {A : ℝ} (hA : 0 < A)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} {y : Space n}
    (h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 A), HasDerivAt (Interval.representative hA (sliceGraph A f G y))
      (axial n (G (point n (x, y)))) x := by
  filter_upwards [Interval.representative_hasDerivAt hA (sliceGraph A f G y),
    sliceGraph_derivative_ae h] with x hx he
  rwa [he] at hx

theorem sliceGraph_representative_unique {A : ℝ} (hA : 0 < A)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} {y : Space n}
    (h : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 A))
    (he : F =ᵐ[volume.restrict (Ioo 0 A)] (fun x => f (point n (x, y)))) :
    EqOn (Interval.representative hA (sliceGraph A f G y)) F (Icc 0 A) :=
  RealLine.continuous_representative_unique hA (Interval.representative_continuous hA _) hF
    ((sliceGraph_representative_ae hA h).trans he.symm)

variable {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
  (hf : HasH1Gradient (domain A B) f G)
include hA ho hb hc hn hf

theorem sliceGraph_norm_sq_ae :
    (fun y => ‖sliceGraph A f G y‖ ^ 2) =ᵐ[volume.restrict B]
      (fun y => (∫ x in Ioo 0 A, ‖f (point n (x, y))‖ ^ 2) +
        (∫ x in Ioo 0 A, ‖axial n (G (point n (x, y)))‖ ^ 2)) :=
  (weak_pair_sections hA ho hb hc hn hf).mono fun _ hy => sliceGraph_norm_sq hy

theorem sliceGraph_norm_sq_integrable :
    Integrable (fun y => ‖sliceGraph A f G y‖ ^ 2) (volume.restrict B) := by
  have hfs := L2Sections.integral_sq_left_integrable (hf.1.comp_measurePreserving (point_restrict A B))
  have hgs := L2Sections.integral_sq_left_integrable
    ((axial n).comp_memLp' (hf.2.1.comp_measurePreserving (point_restrict A B)))
  exact (hfs.add hgs).congr (sliceGraph_norm_sq_ae hA ho hb hc hn hf).symm

theorem integral_sliceGraph_norm_sq :
    (∫ y in B, ‖sliceGraph A f G y‖ ^ 2) =
      (∫ z in domain A B, ‖f z‖ ^ 2) + (∫ z in domain A B, ‖axial n (G z)‖ ^ 2) := by
  rw [integral_congr_ae (sliceGraph_norm_sq_ae hA ho hb hc hn hf)]
  have hfs : MemLp (fun z => f (point n z)) 2
      ((volume.restrict (Ioo 0 A)).prod (volume.restrict B)) :=
    hf.1.comp_measurePreserving (point_restrict A B)
  have hgs : MemLp (fun z => axial n (G (point n z))) 2
      ((volume.restrict (Ioo 0 A)).prod (volume.restrict B)) :=
    (axial n).comp_memLp' (hf.2.1.comp_measurePreserving (point_restrict A B))
  rw [integral_add (L2Sections.integral_sq_left_integrable hfs) (L2Sections.integral_sq_left_integrable hgs)]
  have hfi := L2Sections.integral_sq_left_eq hfs
  have hgi := L2Sections.integral_sq_left_eq hgs
  change (∫ y in B, ∫ x in Ioo 0 A, ‖f (point n (x, y))‖ ^ 2) = _ at hfi
  change (∫ y in B, ∫ x in Ioo 0 A, ‖axial n (G (point n (x, y)))‖ ^ 2) = _ at hgi
  rw [hfi, hgi, integral_point A B (fun z => ‖f z‖ ^ 2),
    integral_point A B (fun z => ‖axial n (G z)‖ ^ 2)]

theorem integral_sliceGraph_norm_sq_le :
    (∫ y in B, ‖sliceGraph A f G y‖ ^ 2) ≤ ‖Sobolev.ofHasH1Gradient hf‖ ^ 2 := by
  rw [integral_sliceGraph_norm_sq hA ho hb hc hn hf, Sobolev.norm_ofHasH1Gradient_sq]
  apply add_le_add le_rfl
  apply integral_mono ((axial n).comp_memLp' hf.2.1).norm.integrable_sq hf.2.1.norm.integrable_sq
  intro z
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (axial_norm_le n (G z))

end HotSpots.Cylinder
