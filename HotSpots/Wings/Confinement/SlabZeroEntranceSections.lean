import HotSpots.Sobolev.Cylinder.SlabTrace
import HotSpots.Core.Interval.IntervalMixedEquation

/-! Zero entrance trace gives zero left value on almost every translated AC
section of the actual slab graph, including weighted graph representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {a b : ℝ} {B : Set (Space n)} (hab : a < b) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem slab_zero_entrance_sections (u : Sobolev.graph (slab a b B))
    (h0 : slabTrace hab ho hb hc hn false u = 0) :
    ∀ᵐ y ∂volume.restrict B,
      RealLine.HasWeakDerivative (Ioo 0 (b - a))
        (fun t => Sobolev.scalarMap _ u (point n (t + a, y)))
        (fun t => axial n (Sobolev.gradientMap _ u (point n (t + a, y)))) ∧
      HotSpots.Interval.ZeroLeft (b - a) (fun t => Sobolev.scalarMap _ u (point n (t + a, y))) := by
  let U := toCanonical a b B u
  have hA := sub_pos.mpr hab
  have hzero : trace hA ho hb hc hn false U = 0 := h0
  have ht := trace_ae hA ho hb hc hn false U
  rw [hzero] at ht
  filter_upwards [weak_pair_sections hA ho hb hc hn (Sobolev.hasH1Gradient U), ht,
    Lp.coeFn_zero ℝ 2 (volume.restrict B),
    ae_section_eq_of_ae (toCanonical_scalar a b B u),
    ae_section_eq_of_ae (toCanonical_gradient a b B u)] with y hy ht hz hs hg
  have hs' : (fun t => Sobolev.scalarMap _ U (point n (t, y))) =ᵐ[volume.restrict (Ioo 0 (b - a))]
      (fun t => Sobolev.scalarMap _ u (point n (t + a, y))) := by
    filter_upwards [hs] with t hst
    exact hst.trans (congrArg (Sobolev.scalarMap _ u) (point_add_shift n t a y))
  have hg' : (fun t => axial n (Sobolev.gradientMap _ U (point n (t, y))))
      =ᵐ[volume.restrict (Ioo 0 (b - a))]
        (fun t => axial n (Sobolev.gradientMap _ u (point n (t + a, y)))) := by
    filter_upwards [hg] with t hgt
    exact congrArg (axial n) (hgt.trans
      (congrArg (Sobolev.gradientMap _ u) (point_add_shift n t a y)))
  refine ⟨hy.congr hs' hg', ?_⟩
  refine ⟨HotSpots.Interval.representative hA (sliceGraph (b - a) _ _ y),
    HotSpots.Interval.representative_ac hA _, (sliceGraph_representative_ae hA hy).trans hs', ?_⟩
  have he := traceValue_eq_representative hA false hy
  simp only [endpoint, Bool.false_eq_true, if_false] at he
  exact he.symm.trans (ht.symm.trans hz)

theorem weightedSlab_zero_entrance_sections (W : WeightedSobolev.Weight (slab a b B))
    (u : WeightedSobolev.graph W) (h0 : weightedSlabTrace hab ho hb hc hn false W u = 0) :
    ∀ᵐ y ∂volume.restrict B,
      RealLine.HasWeakDerivative (Ioo 0 (b - a))
        (fun t => WeightedSobolev.scalarMap W u (point n (t + a, y)))
        (fun t => axial n (WeightedSobolev.gradientMap W u (point n (t + a, y)))) ∧
      HotSpots.Interval.ZeroLeft (b - a)
        (fun t => WeightedSobolev.scalarMap W u (point n (t + a, y))) := by
  have hbaseS : Sobolev.scalarMap _ (WeightedSobolev.toBaseGraph W u)
      =ᵐ[volume.restrict (slab a b B)] WeightedSobolev.scalarMap W u :=
    W.toBase_ae ℝ (WeightedSobolev.scalarMap W u)
  have hbaseG : Sobolev.gradientMap _ (WeightedSobolev.toBaseGraph W u)
      =ᵐ[volume.restrict (slab a b B)] WeightedSobolev.gradientMap W u :=
    W.toBase_ae (Space (n + 1)) (WeightedSobolev.gradientMap W u)
  have hs := ae_section_eq_of_ae (shift_congr_ae a b B hbaseS)
  have hg := ae_section_eq_of_ae (shift_congr_ae a b B hbaseG)
  filter_upwards [slab_zero_entrance_sections hab ho hb hc hn (WeightedSobolev.toBaseGraph W u) h0,
    hs, hg] with y hy hs hg
  have hs' : (fun t => Sobolev.scalarMap _ (WeightedSobolev.toBaseGraph W u) (point n (t + a, y)))
      =ᵐ[volume.restrict (Ioo 0 (b - a))]
        (fun t => WeightedSobolev.scalarMap W u (point n (t + a, y))) := by
    simpa only [point_add_shift] using hs
  have hg' : (fun t => axial n (Sobolev.gradientMap _ (WeightedSobolev.toBaseGraph W u) (point n (t + a, y))))
      =ᵐ[volume.restrict (Ioo 0 (b - a))]
        (fun t => axial n (WeightedSobolev.gradientMap W u (point n (t + a, y)))) := by
    filter_upwards [hg] with t ht
    simpa only [point_add_shift] using congrArg (axial n) ht
  exact ⟨hy.1.congr hs' hg', hy.2.congr hs'⟩

end HotSpots.Cylinder
