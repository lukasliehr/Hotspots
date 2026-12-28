import HotSpots.Sobolev.Cylinder.SlabGraphGluing

/-! Restriction and gluing are inverse on the actual Sobolev graphs.
The full graph is isometric to the space of compatible half pairs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Sobolev

theorem restrict_eq_of_component_ae {d : ℕ} {K U : Set (Space d)} (hUK : U ⊆ K)
    (u : graph K) (v : graph U)
    (hs : scalarMap K u =ᵐ[volume.restrict U] scalarMap U v)
    (hg : gradientMap K u =ᵐ[volume.restrict U] gradientMap U v) : restrict hUK u = v := by
  apply graph_ext
  · exact Lp.ext ((restrict_scalar hUK u).trans hs)
  · exact Lp.ext ((restrict_gradient hUK u).trans hg)

end HotSpots.Sobolev

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem glueSlabs_scalar_left_ae (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.scalarMap _ (glueSlabs hac hcb ho hb hc hn p) =ᵐ[volume.restrict (slab a c B)]
      Sobolev.scalarMap _ p.val.fst :=
  l2join_left_ae hac.le hcb.le ho _ _

theorem glueSlabs_scalar_right_ae (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.scalarMap _ (glueSlabs hac hcb ho hb hc hn p) =ᵐ[volume.restrict (slab c b B)]
      Sobolev.scalarMap _ p.val.snd :=
  l2join_right_ae hac.le hcb.le ho _ _

theorem glueSlabs_gradient_left_ae (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.gradientMap _ (glueSlabs hac hcb ho hb hc hn p) =ᵐ[volume.restrict (slab a c B)]
      Sobolev.gradientMap _ p.val.fst :=
  l2join_left_ae hac.le hcb.le ho _ _

theorem glueSlabs_gradient_right_ae (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.gradientMap _ (glueSlabs hac hcb ho hb hc hn p) =ᵐ[volume.restrict (slab c b B)]
      Sobolev.gradientMap _ p.val.snd :=
  l2join_right_ae hac.le hcb.le ho _ _

theorem restrict_glueSlabs_left (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.restrict (slab_mono (a := a) (b := c) (c := a) (e := b) le_rfl hcb.le)
      (glueSlabs hac hcb ho hb hc hn p) = p.val.fst := by
  apply Sobolev.restrict_eq_of_component_ae
  · exact glueSlabs_scalar_left_ae hac hcb ho hb hc hn p
  · exact glueSlabs_gradient_left_ae hac hcb ho hb hc hn p

theorem restrict_glueSlabs_right (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.restrict (slab_mono (a := c) (b := b) (c := a) (e := b) hac.le le_rfl)
      (glueSlabs hac hcb ho hb hc hn p) = p.val.snd := by
  apply Sobolev.restrict_eq_of_component_ae
  · exact glueSlabs_scalar_right_ae hac hcb ho hb hc hn p
  · exact glueSlabs_gradient_right_ae hac hcb ho hb hc hn p

def restrictSlabs (u : Sobolev.graph (slab a b B)) : matchingSlabs hac hcb ho hb hc hn :=
  ⟨WithLp.toLp 2
    (Sobolev.restrict (slab_mono (a := a) (b := c) (c := a) (e := b) le_rfl hcb.le) u,
     Sobolev.restrict (slab_mono (a := c) (b := b) (c := a) (e := b) hac.le le_rfl) u),
   (mem_matchingSlabs hac hcb ho hb hc hn _).mpr (slab_interface_traces hac hcb ho hb hc hn u)⟩

theorem glue_restrictSlabs (u : Sobolev.graph (slab a b B)) :
    glueSlabs hac hcb ho hb hc hn (restrictSlabs hac hcb ho hb hc hn u) = u := by
  apply Sobolev.graph_ext
  · rw [glueSlabs_scalar]
    apply l2join_eq_of_restrictions hac.le hcb.le ho
    · exact Sobolev.restrict_scalar (slab_mono le_rfl hcb.le) u
    · exact Sobolev.restrict_scalar (slab_mono hac.le le_rfl) u
  · rw [glueSlabs_gradient]
    apply l2join_eq_of_restrictions hac.le hcb.le ho
    · exact Sobolev.restrict_gradient (slab_mono le_rfl hcb.le) u
    · exact Sobolev.restrict_gradient (slab_mono hac.le le_rfl) u

theorem restrictSlabs_glue (p : matchingSlabs hac hcb ho hb hc hn) :
    restrictSlabs hac hcb ho hb hc hn (glueSlabs hac hcb ho hb hc hn p) = p := by
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext (restrict_glueSlabs_left hac hcb ho hb hc hn p)
    (restrict_glueSlabs_right hac hcb ho hb hc hn p)

theorem glueSlabs_surjective : Function.Surjective (glueSlabs hac hcb ho hb hc hn) :=
  fun u => ⟨restrictSlabs hac hcb ho hb hc hn u, glue_restrictSlabs hac hcb ho hb hc hn u⟩

def glueSlabsEquiv : matchingSlabs hac hcb ho hb hc hn ≃ₗᵢ[ℝ] Sobolev.graph (slab a b B) :=
  LinearIsometryEquiv.ofSurjective (glueSlabs hac hcb ho hb hc hn) (glueSlabs_surjective hac hcb ho hb hc hn)

theorem glueSlabsEquiv_symm (u : Sobolev.graph (slab a b B)) :
    (glueSlabsEquiv hac hcb ho hb hc hn).symm u = restrictSlabs hac hcb ho hb hc hn u := by
  apply (glueSlabsEquiv hac hcb ho hb hc hn).injective
  calc
    _ = u := (glueSlabsEquiv hac hcb ho hb hc hn).apply_symm_apply u
    _ = _ := (glue_restrictSlabs hac hcb ho hb hc hn u).symm

end HotSpots.Cylinder
