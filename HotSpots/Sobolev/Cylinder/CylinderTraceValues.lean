import HotSpots.Sobolev.Cylinder.CylinderSliceGraph
import HotSpots.Sobolev.Cylinder.IntervalEndpointFormula

/-! Measurable L2 endpoint values of actual cylinder weak pairs. The
explicit interval formulas give measurability; the sharp section estimate
and Fubini give L2 membership with the required component bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

def endpoint (A : ℝ) (right : Bool) : ℝ := if right then A else 0

theorem endpoint_mem {A : ℝ} (hA : 0 ≤ A) (right : Bool) : endpoint A right ∈ Icc 0 A := by
  cases right <;> simp [endpoint, hA]

def traceValue {n : ℕ} (A : ℝ) (right : Bool) (f : Space (n + 1) → ℝ)
    (G : Space (n + 1) → Space (n + 1)) (y : Space n) : ℝ :=
  if right then RealLine.rightEndpointValue A (fun x => f (point n (x, y)))
    (fun x => axial n (G (point n (x, y))))
  else RealLine.leftEndpointValue A (fun x => f (point n (x, y)))
    (fun x => axial n (G (point n (x, y))))

theorem traceValue_eq_representative {n : ℕ} {A : ℝ} (hA : 0 < A) (right : Bool)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} {y : Space n}
    (hy : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    traceValue A right f G y = Interval.representative hA (sliceGraph A f G y) (endpoint A right) := by
  have hF := Interval.representative_ac hA (sliceGraph A f G y)
  have he := sliceGraph_representative_ae hA hy
  have hd := (sliceGraph_representative_hasDerivAt hA hy).mono fun _ hx => hx.deriv
  cases right
  · exact RealLine.leftEndpointValue_eq hA hF he hd
  · exact RealLine.rightEndpointValue_eq hA hF he hd

theorem traceValue_sq_le {n : ℕ} {A : ℝ} (hA : 0 < A) (right : Bool)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} {y : Space n}
    (hy : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) :
    ‖traceValue A right f G y‖ ^ 2 ≤
      (2 / A) * (∫ x in Ioo 0 A, ‖f (point n (x, y))‖ ^ 2) +
      (2 * A) * (∫ x in Ioo 0 A, ‖axial n (G (point n (x, y)))‖ ^ 2) := by
  rw [traceValue_eq_representative hA right hy]
  exact RealLine.ac_endpoint_sq_le hA (Interval.representative_ac hA _)
    (sliceGraph_representative_ae hA hy)
    ((sliceGraph_representative_hasDerivAt hA hy).mono fun _ hx => hx.deriv)
    hy.1 hy.2.1 (endpoint_mem hA.le right)

theorem traceValue_aestronglyMeasurable {n : ℕ} {A : ℝ} {B : Set (Space n)} (right : Bool)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) :
    AEStronglyMeasurable (traceValue A right f G) (volume.restrict B) := by
  let μ := (volume.restrict (Ioo 0 A)).prod (volume.restrict B)
  have hfp : AEStronglyMeasurable (fun z => f (point n z)) μ :=
    (hf.1.comp_measurePreserving (point_restrict A B)).1
  have hgp : AEStronglyMeasurable (fun z => axial n (G (point n z))) μ :=
    ((axial n).comp_memLp' (hf.2.1.comp_measurePreserving (point_restrict A B))).1
  have hi {q : ℝ × Space n → ℝ} (hq : AEStronglyMeasurable q μ) :
      AEStronglyMeasurable (fun y => ∫ x in Ioo 0 A, q (x, y)) (volume.restrict B) := by
    convert hq.prod_swap.integral_prod_right' using 1
    · apply (BorelSpace.measurable_eq (α := Space n)).trans
      symm
      exact @BorelSpace.measurable_eq (Space n) _ _ inferInstance
    · rfl
  have hfi := hi hfp
  have hleft : AEStronglyMeasurable (fun z : ℝ × Space n => (A - z.1) * axial n (G (point n z))) μ :=
    (continuous_const.sub continuous_fst).aestronglyMeasurable.mul hgp
  have hright : AEStronglyMeasurable (fun z : ℝ × Space n => z.1 * axial n (G (point n z))) μ :=
    continuous_fst.aestronglyMeasurable.mul hgp
  cases right
  · exact (hfi.sub (hi hleft)).const_mul A⁻¹
  · exact (hfi.add (hi hright)).const_mul A⁻¹

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)
  {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
  (hf : HasH1Gradient (domain A B) f G)
include hA ho hb hc hn hf

theorem traceValue_sq_le_ae :
    ∀ᵐ y ∂volume.restrict B, ‖traceValue A right f G y‖ ^ 2 ≤
      (2 / A) * (∫ x in Ioo 0 A, ‖f (point n (x, y))‖ ^ 2) +
      (2 * A) * (∫ x in Ioo 0 A, ‖axial n (G (point n (x, y)))‖ ^ 2) :=
  (weak_pair_sections hA ho hb hc hn hf).mono fun _ hy => traceValue_sq_le hA right hy

theorem traceValue_memLp : MemLp (traceValue A right f G) 2 (volume.restrict B) := by
  have hmeas := traceValue_aestronglyMeasurable right hf
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  have hfs := L2Sections.integral_sq_left_integrable (hf.1.comp_measurePreserving (point_restrict A B))
  have hgs := L2Sections.integral_sq_left_integrable
    ((axial n).comp_memLp' (hf.2.1.comp_measurePreserving (point_restrict A B)))
  apply ((hfs.const_mul (2 / A)).add (hgs.const_mul (2 * A))).mono' (hmeas.norm.pow 2)
  filter_upwards [traceValue_sq_le_ae hA ho hb hc hn right hf] with y hy
  change ‖‖traceValue A right f G y‖ ^ 2‖ ≤ _
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

end HotSpots.Cylinder
