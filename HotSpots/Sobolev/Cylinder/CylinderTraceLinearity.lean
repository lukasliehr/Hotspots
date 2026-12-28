import HotSpots.Sobolev.Cylinder.CylinderTraceValues

/-! Endpoint values respect a.e. scalar representatives and are linear on
actual cylinder weak pairs. Uniqueness of continuous section representatives
proves these facts without pointwise assumptions on the ambient L2 functions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem ae_section_eq_of_ae {n : ℕ} {A : ℝ} {B : Set (Space n)} {E : Type*}
    {f g : Space (n + 1) → E} (hfg : f =ᵐ[volume.restrict (domain A B)] g) :
    ∀ᵐ y ∂volume.restrict B, (fun x => f (point n (x, y))) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun x => g (point n (x, y))) := by
  have hp := (point_restrict A B).quasiMeasurePreserving.ae_eq hfg
  have hs := (Measure.measurePreserving_swap (μ := volume.restrict B) (ν := volume.restrict (Ioo 0 A))).quasiMeasurePreserving.ae_eq hp
  exact Measure.ae_ae_of_ae_prod hs

theorem traceValue_eq_of_continuous {n : ℕ} {A : ℝ} (hA : 0 < A) (right : Bool)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} {y : Space n}
    (hy : RealLine.HasWeakDerivative (Ioo 0 A) (fun x => f (point n (x, y)))
      (fun x => axial n (G (point n (x, y))))) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 A))
    (he : F =ᵐ[volume.restrict (Ioo 0 A)] (fun x => f (point n (x, y)))) :
    traceValue A right f G y = F (endpoint A right) := by
  rw [traceValue_eq_representative hA right hy]
  exact sliceGraph_representative_unique hA hy hF he (endpoint_mem hA.le right)

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)
  {f g : Space (n + 1) → ℝ} {G H : Space (n + 1) → Space (n + 1)}
include hA ho hb hc hn

theorem traceValue_congr_ae (hf : HasH1Gradient (domain A B) f G)
    (hg : HasH1Gradient (domain A B) g H) (he : f =ᵐ[volume.restrict (domain A B)] g) :
    traceValue A right f G =ᵐ[volume.restrict B] traceValue A right g H := by
  filter_upwards [weak_pair_sections hA ho hb hc hn hf, weak_pair_sections hA ho hb hc hn hg,
    ae_section_eq_of_ae he] with y hfy hgy hey
  rw [traceValue_eq_representative hA right hgy]
  exact traceValue_eq_of_continuous hA right hfy (Interval.representative_continuous hA _)
    ((sliceGraph_representative_ae hA hgy).trans hey.symm)

theorem traceValue_add (hf : HasH1Gradient (domain A B) f G)
    (hg : HasH1Gradient (domain A B) g H) :
    traceValue A right (f + g) (G + H) =ᵐ[volume.restrict B]
      (fun y => traceValue A right f G y + traceValue A right g H y) := by
  filter_upwards [weak_pair_sections hA ho hb hc hn hf, weak_pair_sections hA ho hb hc hn hg,
    weak_pair_sections hA ho hb hc hn (hf.add hg)] with y hfy hgy hsum
  have he : (fun x => Interval.representative hA (sliceGraph A f G y) x +
      Interval.representative hA (sliceGraph A g H y) x) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun x => (f + g) (point n (x, y))) :=
    (sliceGraph_representative_ae hA hfy).add (sliceGraph_representative_ae hA hgy)
  have h := traceValue_eq_of_continuous hA right hsum
    ((Interval.representative_continuous hA _).add (Interval.representative_continuous hA _)) he
  rw [h, traceValue_eq_representative hA right hfy, traceValue_eq_representative hA right hgy]
  rfl

theorem traceValue_smul (hf : HasH1Gradient (domain A B) f G) (c : ℝ) :
    traceValue A right (c • f) (c • G) =ᵐ[volume.restrict B]
      (fun y => c * traceValue A right f G y) := by
  filter_upwards [weak_pair_sections hA ho hb hc hn hf,
    weak_pair_sections hA ho hb hc hn (hf.smul c)] with y hfy hsm
  have he : (fun x => c * Interval.representative hA (sliceGraph A f G y) x) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun x => (c • f) (point n (x, y))) := by
    filter_upwards [sliceGraph_representative_ae hA hfy] with x hx
    change c * Interval.representative hA (sliceGraph A f G y) x = c * f (point n (x, y))
    rw [hx]
  have h := traceValue_eq_of_continuous hA right hsm
    (continuousOn_const.mul (Interval.representative_continuous hA _)) he
  rw [h, traceValue_eq_representative hA right hfy]
  rfl

end HotSpots.Cylinder
