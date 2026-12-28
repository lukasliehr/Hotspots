import HotSpots.Sobolev.Cylinder.SlabFiberGreen
import HotSpots.Sobolev.Cylinder.SlabIntegration

/-! Fiber integration by parts with the actual weighted slab representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem slab_ae_section_eq_of_ae {n : ℕ} {a b : ℝ} {B : Set (Space n)} {E : Type*}
    {f g : Space (n + 1) → E} (hfg : f =ᵐ[volume.restrict (slab a b B)] g) :
    ∀ᵐ y ∂volume.restrict B, (fun x => f (point n (x, y))) =ᵐ[volume.restrict (Ioo a b)]
      (fun x => g (point n (x, y))) := by
  have hp := (point_slab_restrict a b B).quasiMeasurePreserving.ae_eq hfg
  have hs := (Measure.measurePreserving_swap (μ := volume.restrict B)
    (ν := volume.restrict (Ioo a b))).quasiMeasurePreserving.ae_eq hp
  exact Measure.ae_ae_of_ae_prod hs

theorem weightedSlabTrace_all_fiber_green {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (W : WeightedSobolev.Weight (slab a b B))
    (u : WeightedSobolev.graph W) :
    ∀ᵐ y ∂volume.restrict B, ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ →
      (∫ x in Ioo a b, axial n (WeightedSobolev.gradientMap W u (point n (x, y))) * ψ x) =
        weightedSlabTrace hab ho hb hc hn true W u y * ψ b -
          weightedSlabTrace hab ho hb hc hn false W u y * ψ a -
          ∫ x in Ioo a b, WeightedSobolev.scalarMap W u (point n (x, y)) * deriv ψ x := by
  let U := WeightedSobolev.toBaseGraph W u
  filter_upwards [slabTrace_all_fiber_green hab ho hb hc hn U,
    slab_ae_section_eq_of_ae (W.ae_iff.mp (WeightedSobolev.scalar_toBaseGraph_ae W u)),
    slab_ae_section_eq_of_ae (W.ae_iff.mp (WeightedSobolev.gradient_toBaseGraph_ae W u))]
    with y hy hs hg
  intro ψ hψ
  have h := hy ψ hψ
  have hleft : (∫ x in Ioo a b, axial n (Sobolev.gradientMap _ U (point n (x, y))) * ψ x) =
      ∫ x in Ioo a b, axial n (WeightedSobolev.gradientMap W u (point n (x, y))) * ψ x := by
    apply integral_congr_ae
    exact hg.mono fun x hx => congrArg (fun v : Space (n + 1) => axial n v * ψ x) hx
  have hright : (∫ x in Ioo a b, Sobolev.scalarMap _ U (point n (x, y)) * deriv ψ x) =
      ∫ x in Ioo a b, WeightedSobolev.scalarMap W u (point n (x, y)) * deriv ψ x := by
    apply integral_congr_ae
    exact hs.mono fun x hx => congrArg (fun v : ℝ => v * deriv ψ x) hx
  rw [hleft, hright] at h
  exact h

end HotSpots.Cylinder
