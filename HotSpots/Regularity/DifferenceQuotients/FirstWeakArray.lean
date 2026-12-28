import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrays
import HotSpots.Regularity.DifferenceQuotients.CoordinateWeakGradient
import HotSpots.Regularity.DifferenceQuotients.L2CoordinateReconstruction

/-! Order-one weak arrays coincide with the original scalar/vector weak graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d : ℕ} {D : Set (Space d)}

def first (a : Fin d) : Word d 1 := prepend a (root d 1) (by change (0 : ℕ) < 1; decide)

theorem word_zero_eq_root (w : Word d 1) (h : w.1.val = 0) : w = root d 1 := by
  obtain ⟨⟨k, hk⟩, w⟩ := w
  change k = 0 at h
  subst k
  congr 1
  funext i
  exact Fin.elim0 i

def oneGradient (u : Ambient D 1) : Sobolev.VectorL2 D :=
  L2Coordinates.reconstruct (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ)
    (fun a => u (first a))

theorem oneGradient_ae (u : Ambient D 1) (a : Fin d) :
    (fun x => inner ℝ (oneGradient u x) (EuclideanSpace.single a 1)) =ᵐ[volume.restrict D]
      u (first a) := by
  simpa only [oneGradient, EuclideanSpace.basisFun_apply, real_inner_comm] using!
    L2Coordinates.reconstruct_coordinate_ae (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ)
      (fun a => u (first a)) a

theorem one_mem_graph_iff (u : Ambient D 1) : u ∈ graph D 1 ↔
    HasH1Gradient D (u (root d 1)) (oneGradient u) := by
  rw [hasH1Gradient_iff_weakPartials (Lp.memLp _) (Lp.memLp _), mem_graph_iff]
  constructor
  · intro h a
    exact (h (root d 1) (by change (0 : ℕ) < 1; decide) a).congr EventuallyEq.rfl (oneGradient_ae u a).symm
  · intro h w hw a
    have he : w = root d 1 := word_zero_eq_root w (by omega)
    subst w
    exact (h a).congr EventuallyEq.rfl (oneGradient_ae u a)

def ofScalarGradient (f : Sobolev.ScalarL2 D) (G : Sobolev.VectorL2 D) : Ambient D 1 :=
  WithLp.toLp 2 (fun w : Word d 1 => if h : w.1.val = 0 then f else
    L2Coordinates.coordinate (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ)
      (w.2 ⟨0, by have hk := w.1.isLt; omega⟩) G)

theorem ofScalarGradient_root (f : Sobolev.ScalarL2 D) (G : Sobolev.VectorL2 D) :
    ofScalarGradient f G (root d 1) = f := by simp [ofScalarGradient, root]

theorem ofScalarGradient_first (f : Sobolev.ScalarL2 D) (G : Sobolev.VectorL2 D) (a : Fin d) :
    ofScalarGradient f G (first a) =
      L2Coordinates.coordinate (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ) a G := by
  simp [ofScalarGradient, first, prepend, root]

theorem oneGradient_ofScalarGradient (f : Sobolev.ScalarL2 D) (G : Sobolev.VectorL2 D) :
    oneGradient (ofScalarGradient f G) = G := by
  simp only [oneGradient, ofScalarGradient_first, L2Coordinates.reconstruct_coordinate]

theorem ofScalarGradient_mem {f : Sobolev.ScalarL2 D} {G : Sobolev.VectorL2 D}
    (h : HasH1Gradient D f G) : ofScalarGradient f G ∈ graph D 1 := by
  rw [one_mem_graph_iff, ofScalarGradient_root, oneGradient_ofScalarGradient]
  exact h

/-- Every original graph element supplies an array with its exact L2 components. -/
theorem exists_one_array (u : Sobolev.graph D) :
    ∃ A : graph D 1, scalarMap D 1 A = Sobolev.scalarMap D u ∧
      oneGradient A.val = Sobolev.gradientMap D u := by
  let A : graph D 1 := ⟨ofScalarGradient (Sobolev.scalarMap D u) (Sobolev.gradientMap D u),
    ofScalarGradient_mem (Sobolev.hasH1Gradient u)⟩
  exact ⟨A, ofScalarGradient_root (Sobolev.scalarMap D u) (Sobolev.gradientMap D u),
    oneGradient_ofScalarGradient (Sobolev.scalarMap D u) (Sobolev.gradientMap D u)⟩

/-- Every array supplies an original graph element with the same two components. -/
theorem exists_original_graph (A : graph D 1) :
    ∃ u : Sobolev.graph D, Sobolev.scalarMap D u = scalarMap D 1 A ∧
      Sobolev.gradientMap D u = oneGradient A.val := by
  have h := (one_mem_graph_iff A.val).mp A.property
  refine ⟨Sobolev.ofHasH1Gradient h, ?_, ?_⟩
  · exact Lp.ext (Sobolev.scalar_ofHasH1Gradient h)
  · exact Lp.ext (Sobolev.gradient_ofHasH1Gradient h)

end HotSpots.WeakArray
