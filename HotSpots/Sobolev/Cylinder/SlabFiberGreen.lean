import HotSpots.Sobolev.Cylinder.SlabTrace
import HotSpots.Sobolev.Cylinder.CylinderFiberGreen

/-! Fiber integration by parts on arbitrary axial intervals. One common
full-measure set works for every C1 scalar test. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem RealLine.integral_add_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    (∫ s in Ioo 0 (b - a), f (s + a)) = ∫ t in Ioo a b, f t := by
  calc
    _ = ∫ s in (0 : ℝ)..(b - a), f (s + a) := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hab), restrict_Ioo_eq_restrict_Ioc]
    _ = ∫ t in a..b, f t := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
    _ = _ := by rw [intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]

theorem RealLine.integral_shift_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E}
    (he : f =ᵐ[volume.restrict (Ioo 0 (b - a))] (fun s => g (s + a))) :
    (∫ s in Ioo 0 (b - a), f s) = ∫ t in Ioo a b, g t :=
  (integral_congr_ae he).trans (RealLine.integral_add_interval hab g)

theorem RealLine.green_translate {a b l r : ℝ} (hab : a ≤ b)
    {f g F G : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Ioo 0 (b - a))] (fun s => F (s + a)))
    (hg : g =ᵐ[volume.restrict (Ioo 0 (b - a))] (fun s => G (s + a)))
    (hgreen : ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 (b - a) →
      (∫ s in Ioo 0 (b - a), g s * ψ s) = r * ψ (b - a) - l * ψ 0 -
        ∫ s in Ioo 0 (b - a), f s * deriv ψ s) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ →
      (∫ s in Ioo a b, G s * ψ s) = r * ψ b - l * ψ a - ∫ s in Ioo a b, F s * deriv ψ s := by
  intro ψ hψ
  have hψac : AbsolutelyContinuousOnInterval (fun s => ψ (s + a)) 0 (b - a) :=
    (hψ.comp (contDiff_id.add contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
  have hd (s : ℝ) : deriv (fun t => ψ (t + a)) s = deriv ψ (s + a) := by
    simpa only [mul_one, Function.comp_def, id_eq] using
      (((hψ.differentiable (by simp)).differentiableAt).hasDerivAt.comp s
        ((hasDerivAt_id s).add_const a)).deriv
  have hl : (∫ s in Ioo 0 (b - a), g s * ψ (s + a)) = ∫ t in Ioo a b, G t * ψ t := by
    apply RealLine.integral_shift_congr_ae hab
    exact hg.mul EventuallyEq.rfl
  have hr : (∫ s in Ioo 0 (b - a), f s * deriv (fun t => ψ (t + a)) s) =
      ∫ t in Ioo a b, F t * deriv ψ t := by
    apply RealLine.integral_shift_congr_ae hab
    exact hf.mul (Eventually.of_forall hd)
  have ht := hgreen (fun s => ψ (s + a)) hψac
  rw [hl, hr, sub_add_cancel, zero_add] at ht
  exact ht

namespace Cylinder

theorem slabTrace_all_fiber_green {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (u : Sobolev.graph (slab a b B)) :
    ∀ᵐ y ∂volume.restrict B, ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ →
      (∫ x in Ioo a b, axial n (Sobolev.gradientMap (slab a b B) u (point n (x, y))) * ψ x) =
        slabTrace hab ho hb hc hn true u y * ψ b - slabTrace hab ho hb hc hn false u y * ψ a -
          ∫ x in Ioo a b, Sobolev.scalarMap (slab a b B) u (point n (x, y)) * deriv ψ x := by
  let U := toCanonical a b B u
  filter_upwards [trace_all_fiber_green (sub_pos.mpr hab) ho hb hc hn U,
    ae_section_eq_of_ae (toCanonical_scalar a b B u),
    ae_section_eq_of_ae (toCanonical_gradient a b B u)] with y hgreen hs hg
  apply RealLine.green_translate hab.le
    (f := fun s => Sobolev.scalarMap (domain (b - a) B) U (point n (s, y)))
    (g := fun s => axial n (Sobolev.gradientMap (domain (b - a) B) U (point n (s, y))))
  · filter_upwards [hs] with s hss
    exact hss.trans (congrArg (Sobolev.scalarMap (slab a b B) u) (point_add_shift n s a y))
  · filter_upwards [hg] with s hgs
    exact congrArg (axial n)
      (hgs.trans (congrArg (Sobolev.gradientMap (slab a b B) u) (point_add_shift n s a y)))
  · exact hgreen

end Cylinder
end HotSpots
