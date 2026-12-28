import HotSpots.Sobolev.Cylinder.CylinderSlices
import HotSpots.Regularity.DifferenceQuotients.IntervalDifferenceRepresentative

/-! The actual AC identity for finite axial differences on smaller cylinders.
The transverse set is not shrunk, so its physical boundary causes no loss. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder
variable {n : ℕ} {A : ℝ} {B : Set (Space n)}

def window (J : Set ℝ) (B : Set (Space n)) : Set (Space (n + 1)) :=
  coordinate n ⁻¹' (J ×ˢ B)

theorem coordinate_window (J : Set ℝ) (B : Set (Space n)) :
    MeasurePreserving (coordinate n) (volume.restrict (window J B))
      ((volume.restrict J).prod (volume.restrict B)) := by
  refine ⟨(coordinate n).continuous.measurable, ?_⟩
  have he := (coordinate n).toHomeomorph.toMeasurableEquiv.restrict_map volume (J ×ˢ B)
  change (Measure.map (coordinate n) volume).restrict (J ×ˢ B) =
    Measure.map (coordinate n) (volume.restrict (window J B)) at he
  rw [← he, (coordinate_preserving n).map_eq]
  exact (Measure.prod_restrict (μ := volume) (ν := volume) J B).symm

theorem point_add_axis (n : ℕ) (x h : ℝ) (y : Space n) :
    point n (x, y) + h • axis n = point n (x + h, y) := by
  rw [axis, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem ac_difference_sections (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) {f : Space (n + 1) → ℝ}
    {G : Space (n + 1) → Space (n + 1)} (hf : HasH1Gradient (domain A B) f G)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    {h : ℝ} (hh : h ≠ 0) (hshift : MapsTo (fun x => x + h) J (Ioo 0 A)) :
    ∀ᵐ y ∂volume.restrict B,
      (fun x => (f (point n (x + h, y)) - f (point n (x, y))) / h) =ᵐ[volume.restrict J]
        (fun x => ∫ θ in (0 : ℝ)..1, axial n (G (point n (x + θ * h, y)))) := by
  filter_upwards [ac_sections hA ho hb hc hn hf] with y hy
  obtain ⟨F, hF, he, hd⟩ := hy
  exact RealLine.ac_difference_representative hA.le hF he (hd.mono fun x hx => hx.deriv)
    hJ hsub hh hshift

theorem ac_difference_identity (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) {f : Space (n + 1) → ℝ}
    {G : Space (n + 1) → Space (n + 1)} (hf : HasH1Gradient (domain A B) f G)
    (hmf : StronglyMeasurable f) (hmG : StronglyMeasurable G)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    {h : ℝ} (hh : h ≠ 0) (hshift : MapsTo (fun x => x + h) J (Ioo 0 A)) :
    (fun z => (f (z + h • axis n) - f z) / h) =ᵐ[volume.restrict (window J B)]
      (fun z => ∫ θ in (0 : ℝ)..1, axial n (G (z + (θ * h) • axis n))) := by
  have hleft : Measurable (fun z : ℝ × Space n =>
      (f (point n (z.1 + h, z.2)) - f (point n (z.1, z.2))) / h) := by
    exact ((hmf.measurable.comp (by fun_prop)).sub (hmf.measurable.comp
      (point n).continuous.measurable)).div_const h
  have hright : Measurable (fun z : ℝ × Space n =>
      ∫ θ in (0 : ℝ)..1, axial n (G (point n (z.1 + θ * h, z.2)))) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    have hjoint : StronglyMeasurable (fun p : (ℝ × Space n) × ℝ =>
        axial n (G (point n (p.1.1 + p.2 * h, p.1.2)))) :=
      (axial n).continuous.comp_stronglyMeasurable
        (hmG.comp_measurable (by fun_prop : Measurable (fun p : (ℝ × Space n) × ℝ =>
          point n (p.1.1 + p.2 * h, p.1.2))))
    exact hjoint.integral_prod_right'.measurable
  have hmeas := measurableSet_eq_fun hleft hright
  have hae := ac_difference_sections hA ho hb hc hn hf hJ hsub hh hshift
  have hp : (fun z : ℝ × Space n =>
      (f (point n (z.1 + h, z.2)) - f (point n z)) / h) =ᵐ[(volume.restrict J).prod (volume.restrict B)]
      (fun z => ∫ θ in (0 : ℝ)..1, axial n (G (point n (z.1 + θ * h, z.2)))) := by
    exact (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hae)
  have he := (coordinate_window J B).quasiMeasurePreserving.ae_eq hp
  filter_upwards [he] with z hz
  simp only [Function.comp_def] at hz
  simpa only [← point_add_axis, Prod.eta, point_coordinate] using hz

end HotSpots.Cylinder
