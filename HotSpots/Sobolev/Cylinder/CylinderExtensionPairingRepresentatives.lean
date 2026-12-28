import HotSpots.Sobolev.Cylinder.CylinderExtensionRepresentatives

/-! Scalar and energy integrands of two extensions agree with the same
half integrand on each side, after reflection. Both odd signs cancel. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem inner_pair_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {F G f g : α → E} (R : E → E)
    (hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y)
    (hf : F =ᵐ[μ] (fun z => R (f z))) (hg : G =ᵐ[μ] (fun z => R (g z))) :
    (fun z => inner ℝ (F z) (G z)) =ᵐ[μ] (fun z => inner ℝ (f z) (g z)) := by
  filter_upwards [hf, hg] with z hz hw
  exact (congrArg₂ (inner ℝ) hz hw).trans (hR (f z) (g z))

namespace Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem evenExtension_scalar_pair_left (u v : Sobolev.graph (domain A B)) :
    (fun z => inner ℝ (Sobolev.scalarMap (slab (-A) A B) (evenExtension hA ho hb hc hn u) z)
      (Sobolev.scalarMap (slab (-A) A B) (evenExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (slab (-A) 0 B)]
        (fun z => inner ℝ (Sobolev.scalarMap (domain A B) u (reflection n z)) (Sobolev.scalarMap (domain A B) v (reflection n z))) := by
  apply inner_pair_ae id (fun _ _ => rfl)
  · exact evenExtension_scalar_left hA ho hb hc hn u
  · exact evenExtension_scalar_left hA ho hb hc hn v

theorem evenExtension_scalar_pair_right (u v : Sobolev.graph (domain A B)) :
    (fun z => inner ℝ (Sobolev.scalarMap (slab (-A) A B) (evenExtension hA ho hb hc hn u) z)
      (Sobolev.scalarMap (slab (-A) A B) (evenExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (domain A B)]
        (fun z => inner ℝ (Sobolev.scalarMap (domain A B) u z) (Sobolev.scalarMap (domain A B) v z)) := by
  apply inner_pair_ae id (fun _ _ => rfl)
  · exact evenExtension_scalar_right hA ho hb hc hn u
  · exact evenExtension_scalar_right hA ho hb hc hn v

theorem evenExtension_gradient_pair_left (u v : Sobolev.graph (domain A B)) :
    (fun z => inner ℝ (Sobolev.gradientMap (slab (-A) A B) (evenExtension hA ho hb hc hn u) z)
      (Sobolev.gradientMap (slab (-A) A B) (evenExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (slab (-A) 0 B)]
        (fun z => inner ℝ (Sobolev.gradientMap (domain A B) u (reflection n z)) (Sobolev.gradientMap (domain A B) v (reflection n z))) := by
  apply inner_pair_ae (reflection n) (fun x y => (reflection n).inner_map_map x y)
  · exact evenExtension_gradient_left hA ho hb hc hn u
  · exact evenExtension_gradient_left hA ho hb hc hn v

theorem evenExtension_gradient_pair_right (u v : Sobolev.graph (domain A B)) :
    (fun z => inner ℝ (Sobolev.gradientMap (slab (-A) A B) (evenExtension hA ho hb hc hn u) z)
      (Sobolev.gradientMap (slab (-A) A B) (evenExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (domain A B)]
        (fun z => inner ℝ (Sobolev.gradientMap (domain A B) u z) (Sobolev.gradientMap (domain A B) v z)) := by
  apply inner_pair_ae id (fun _ _ => rfl)
  · exact evenExtension_gradient_right hA ho hb hc hn u
  · exact evenExtension_gradient_right hA ho hb hc hn v

theorem oddExtension_scalar_pair_left (u v : halfZeroTrace hA ho hb hc hn) :
    (fun z => inner ℝ (Sobolev.scalarMap (slab (-A) A B) (oddExtension hA ho hb hc hn u) z)
      (Sobolev.scalarMap (slab (-A) A B) (oddExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (slab (-A) 0 B)]
        (fun z => inner ℝ (Sobolev.scalarMap (domain A B) u.val (reflection n z)) (Sobolev.scalarMap (domain A B) v.val (reflection n z))) := by
  apply inner_pair_ae Neg.neg (fun _ _ => inner_neg_neg _ _)
  · exact oddExtension_scalar_left hA ho hb hc hn u
  · exact oddExtension_scalar_left hA ho hb hc hn v

theorem oddExtension_scalar_pair_right (u v : halfZeroTrace hA ho hb hc hn) :
    (fun z => inner ℝ (Sobolev.scalarMap (slab (-A) A B) (oddExtension hA ho hb hc hn u) z)
      (Sobolev.scalarMap (slab (-A) A B) (oddExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (domain A B)]
        (fun z => inner ℝ (Sobolev.scalarMap (domain A B) u.val z) (Sobolev.scalarMap (domain A B) v.val z)) := by
  apply inner_pair_ae id (fun _ _ => rfl)
  · exact oddExtension_scalar_right hA ho hb hc hn u
  · exact oddExtension_scalar_right hA ho hb hc hn v

theorem oddExtension_gradient_pair_left (u v : halfZeroTrace hA ho hb hc hn) :
    (fun z => inner ℝ (Sobolev.gradientMap (slab (-A) A B) (oddExtension hA ho hb hc hn u) z)
      (Sobolev.gradientMap (slab (-A) A B) (oddExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (slab (-A) 0 B)]
        (fun z => inner ℝ (Sobolev.gradientMap (domain A B) u.val (reflection n z)) (Sobolev.gradientMap (domain A B) v.val (reflection n z))) := by
  apply inner_pair_ae (fun x => -reflection n x) (fun x y => (inner_neg_neg _ _).trans ((reflection n).inner_map_map x y))
  · exact oddExtension_gradient_left hA ho hb hc hn u
  · exact oddExtension_gradient_left hA ho hb hc hn v

theorem oddExtension_gradient_pair_right (u v : halfZeroTrace hA ho hb hc hn) :
    (fun z => inner ℝ (Sobolev.gradientMap (slab (-A) A B) (oddExtension hA ho hb hc hn u) z)
      (Sobolev.gradientMap (slab (-A) A B) (oddExtension hA ho hb hc hn v) z)) =ᵐ[volume.restrict (domain A B)]
        (fun z => inner ℝ (Sobolev.gradientMap (domain A B) u.val z) (Sobolev.gradientMap (domain A B) v.val z)) := by
  apply inner_pair_ae id (fun _ _ => rfl)
  · exact oddExtension_gradient_right hA ho hb hc hn u
  · exact oddExtension_gradient_right hA ho hb hc hn v

end Cylinder
end HotSpots
