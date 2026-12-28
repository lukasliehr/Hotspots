import HotSpots.Sobolev.Cylinder.CylinderTraceValues

/-! The sharp integrated endpoint estimate for actual cylinder weak pairs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)
  {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
  (hf : HasH1Gradient (domain A B) f G)
include hA ho hb hc hn hf

theorem integral_traceValue_sq_le :
    (∫ y in B, ‖traceValue A right f G y‖ ^ 2) ≤
      (2 / A) * (∫ z in domain A B, ‖f z‖ ^ 2) +
      (2 * A) * (∫ z in domain A B, ‖axial n (G z)‖ ^ 2) := by
  have hfs : MemLp (fun z => f (point n z)) 2
      ((volume.restrict (Ioo 0 A)).prod (volume.restrict B)) :=
    hf.1.comp_measurePreserving (point_restrict A B)
  have hgs : MemLp (fun z => axial n (G (point n z))) 2
      ((volume.restrict (Ioo 0 A)).prod (volume.restrict B)) :=
    (axial n).comp_memLp' (hf.2.1.comp_measurePreserving (point_restrict A B))
  have hi := integral_mono_ae (traceValue_memLp hA ho hb hc hn right hf).norm.integrable_sq
    (((L2Sections.integral_sq_left_integrable hfs).const_mul (2 / A)).add
      ((L2Sections.integral_sq_left_integrable hgs).const_mul (2 * A)))
    (traceValue_sq_le_ae hA ho hb hc hn right hf)
  change (∫ y in B, ‖traceValue A right f G y‖ ^ 2) ≤
    ∫ y in B, (2 / A) * (∫ x in Ioo 0 A, ‖f (point n (x, y))‖ ^ 2) +
      (2 * A) * (∫ x in Ioo 0 A, ‖axial n (G (point n (x, y)))‖ ^ 2) at hi
  rw [integral_add ((L2Sections.integral_sq_left_integrable hfs).const_mul (2 / A))
    ((L2Sections.integral_sq_left_integrable hgs).const_mul (2 * A)),
    integral_const_mul, integral_const_mul] at hi
  have hfi := L2Sections.integral_sq_left_eq hfs
  have hgi := L2Sections.integral_sq_left_eq hgs
  change (∫ y in B, ∫ x in Ioo 0 A, ‖f (point n (x, y))‖ ^ 2) = _ at hfi
  change (∫ y in B, ∫ x in Ioo 0 A, ‖axial n (G (point n (x, y)))‖ ^ 2) = _ at hgi
  rw [hfi, hgi, integral_point A B (fun z => ‖f z‖ ^ 2),
    integral_point A B (fun z => ‖axial n (G z)‖ ^ 2)] at hi
  exact hi

end HotSpots.Cylinder
