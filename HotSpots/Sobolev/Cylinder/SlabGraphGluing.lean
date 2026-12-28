import HotSpots.Sobolev.Cylinder.SlabAmbientGluing

/-! The compatible pair of half-slab graphs maps isometrically into the
full graph, with the exact scalar and energy sum identities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Sobolev

theorem ofHasH1Gradient_pair {d : ℕ} {K : Set (Space d)} (u : graph K) :
    ofHasH1Gradient (hasH1Gradient u) = u := by
  apply graph_ext
  · exact Lp.ext (scalar_ofHasH1Gradient (hasH1Gradient u))
  · exact Lp.ext (gradient_ofHasH1Gradient (hasH1Gradient u))

theorem graph_norm_sq_components {d : ℕ} {K : Set (Space d)} (u : graph K) :
    ‖u‖ ^ 2 = ‖scalarMap K u‖ ^ 2 + ‖gradientMap K u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

end HotSpots.Sobolev

namespace HotSpots.Cylinder

abbrev SlabPair {n : ℕ} (a c b : ℝ) (B : Set (Space n)) :=
  WithLp 2 (Sobolev.graph (slab a c B) × Sobolev.graph (slab c b B))

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

def matchingSlabs : Submodule ℝ (SlabPair a c b B) :=
  ((slabTrace hac ho hb hc hn true).comp (WithLp.fstL 2 ℝ _ _) -
    (slabTrace hcb ho hb hc hn false).comp (WithLp.sndL 2 ℝ _ _)).ker

theorem mem_matchingSlabs (p : SlabPair a c b B) :
    p ∈ matchingSlabs hac hcb ho hb hc hn ↔
      slabTrace hac ho hb hc hn true p.fst = slabTrace hcb ho hb hc hn false p.snd := by
  change (slabTrace hac ho hb hc hn true p.fst - slabTrace hcb ho hb hc hn false p.snd = 0) ↔ _
  exact sub_eq_zero

def glueAmbient (p : SlabPair a c b B) : Sobolev.Ambient (slab a b B) :=
  WithLp.toLp 2
    (l2join hac.le hcb.le ho (Sobolev.scalarMap _ p.fst) (Sobolev.scalarMap _ p.snd),
     l2join hac.le hcb.le ho (Sobolev.gradientMap _ p.fst) (Sobolev.gradientMap _ p.snd))

theorem glueAmbient_add (p q : SlabPair a c b B) :
    glueAmbient hac hcb ho (p + q) = glueAmbient hac hcb ho p + glueAmbient hac hcb ho q := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact l2join_add hac.le hcb.le ho (Sobolev.scalarMap _ p.fst) (Sobolev.scalarMap _ q.fst)
      (Sobolev.scalarMap _ p.snd) (Sobolev.scalarMap _ q.snd)
  · exact l2join_add hac.le hcb.le ho (Sobolev.gradientMap _ p.fst) (Sobolev.gradientMap _ q.fst)
      (Sobolev.gradientMap _ p.snd) (Sobolev.gradientMap _ q.snd)

theorem glueAmbient_smul (r : ℝ) (p : SlabPair a c b B) :
    glueAmbient hac hcb ho (r • p) = r • glueAmbient hac hcb ho p := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact l2join_smul hac.le hcb.le ho r (Sobolev.scalarMap _ p.fst) (Sobolev.scalarMap _ p.snd)
  · exact l2join_smul hac.le hcb.le ho r (Sobolev.gradientMap _ p.fst) (Sobolev.gradientMap _ p.snd)

theorem glueAmbient_norm (p : SlabPair a c b B) : ‖glueAmbient hac hcb ho p‖ = ‖p‖ := by
  have h := l2join_pair_norm hac.le hcb.le ho
    (Sobolev.scalarMap _ p.fst) (Sobolev.scalarMap _ p.snd)
    (Sobolev.gradientMap _ p.fst) (Sobolev.gradientMap _ p.snd)
  change ‖glueAmbient hac hcb ho p‖ = ‖WithLp.toLp 2 (p.fst.val, p.snd.val)‖ at h
  rw [h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (p.fst.val, p.snd.val))).trans
    (WithLp.prod_norm_sq_eq_of_L2 p).symm

theorem join_graph_hasH1Gradient (u : Sobolev.graph (slab a c B)) (v : Sobolev.graph (slab c b B))
    (ht : slabTrace hac ho hb hc hn true u = slabTrace hcb ho hb hc hn false v) :
    HasH1Gradient (slab a b B)
      (joinAt c (Sobolev.scalarMap _ u) (Sobolev.scalarMap _ v) (fun _ => 0))
      (joinAt c (Sobolev.gradientMap _ u) (Sobolev.gradientMap _ v) (fun _ => 0)) := by
  apply (joinAt_hasH1Gradient_iff hac hcb ho hb hc hn
    (Sobolev.hasH1Gradient u) (Sobolev.hasH1Gradient v) (fun _ => 0) (fun _ => 0)).mpr
  simpa only [Sobolev.ofHasH1Gradient_pair] using ht

theorem glueAmbient_mem (p : matchingSlabs hac hcb ho hb hc hn) :
    glueAmbient hac hcb ho p.val ∈ Sobolev.graph (slab a b B) := by
  apply (Sobolev.mem_graph_iff _).mpr
  refine HasH1Gradient.congr
    (f := joinAt c (Sobolev.scalarMap _ p.val.fst) (Sobolev.scalarMap _ p.val.snd) (fun _ => 0))
    (G := joinAt c (Sobolev.gradientMap _ p.val.fst) (Sobolev.gradientMap _ p.val.snd) (fun _ => 0)) ?_ ?_ ?_
  · apply join_graph_hasH1Gradient hac hcb ho hb hc hn p.val.fst p.val.snd
    exact (mem_matchingSlabs hac hcb ho hb hc hn p.val).mp p.property
  · exact (l2join_ae hac.le hcb.le ho (Sobolev.scalarMap _ p.val.fst) (Sobolev.scalarMap _ p.val.snd)).symm
  · exact (l2join_ae hac.le hcb.le ho (Sobolev.gradientMap _ p.val.fst) (Sobolev.gradientMap _ p.val.snd)).symm

def glueSlabs : matchingSlabs hac hcb ho hb hc hn →ₗᵢ[ℝ] Sobolev.graph (slab a b B) where
  toFun p := ⟨glueAmbient hac hcb ho p.val, glueAmbient_mem hac hcb ho hb hc hn p⟩
  map_add' p q := Subtype.ext (glueAmbient_add hac hcb ho p.val q.val)
  map_smul' r p := Subtype.ext (glueAmbient_smul hac hcb ho r p.val)
  norm_map' p := glueAmbient_norm hac hcb ho p.val

theorem glueSlabs_scalar (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.scalarMap (slab a b B) (glueSlabs hac hcb ho hb hc hn p) =
      l2join hac.le hcb.le ho (Sobolev.scalarMap _ p.val.fst) (Sobolev.scalarMap _ p.val.snd) := rfl

theorem glueSlabs_gradient (p : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.gradientMap (slab a b B) (glueSlabs hac hcb ho hb hc hn p) =
      l2join hac.le hcb.le ho (Sobolev.gradientMap _ p.val.fst) (Sobolev.gradientMap _ p.val.snd) := rfl

theorem glueSlabs_scalar_inner (p q : matchingSlabs hac hcb ho hb hc hn) :
    inner ℝ (Sobolev.scalarMap _ (glueSlabs hac hcb ho hb hc hn p))
      (Sobolev.scalarMap _ (glueSlabs hac hcb ho hb hc hn q)) =
      inner ℝ (Sobolev.scalarMap _ p.val.fst) (Sobolev.scalarMap _ q.val.fst) +
      inner ℝ (Sobolev.scalarMap _ p.val.snd) (Sobolev.scalarMap _ q.val.snd) :=
  l2join_inner hac.le hcb.le ho _ _ _ _

theorem glueSlabs_energy (p q : matchingSlabs hac hcb ho hb hc hn) :
    Sobolev.energy (glueSlabs hac hcb ho hb hc hn p) (glueSlabs hac hcb ho hb hc hn q) =
      Sobolev.energy p.val.fst q.val.fst + Sobolev.energy p.val.snd q.val.snd :=
  l2join_inner hac.le hcb.le ho _ _ _ _

end HotSpots.Cylinder
