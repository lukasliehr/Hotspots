import HotSpots.Regularity.DifferenceQuotients.WeakPartialGraph

/-! Finite arrays of actual distributional L2 coordinate derivatives.
Every edge is a closed compact-test identity; the norm is a sum of squares. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

/-- Ordered coordinate words of every length from zero through m. -/
abbrev Word (d m : ℕ) := (k : Fin (m + 1)) × (Fin k.val → Fin d)

def root (d m : ℕ) : Word d m := ⟨⟨0, by omega⟩, Fin.elim0⟩

def prepend (a : Fin d) (w : Word d m) (h : w.1.val < m) : Word d m :=
  ⟨⟨w.1.val + 1, by omega⟩, Fin.cons a w.2⟩

abbrev Ambient (D : Set (Space d)) (m : ℕ) := PiLp 2 (fun _ : Word d m => WeakPartial.Scalar D)

def component (D : Set (Space d)) (m : ℕ) (w : Word d m) :
    Ambient D m →L[ℝ] WeakPartial.Scalar D := PiLp.proj 2 _ w

def functional (w : Word d m) (h : w.1.val < m) (a : Fin d) (φ : Sobolev.Test D) :
    Ambient D m →L[ℝ] ℝ :=
  (innerSL ℝ (φ.scalar (EuclideanSpace.single a 1))).comp (component D m w) +
    (innerSL ℝ (WeakPartial.testValue φ)).comp (component D m (prepend a w h))

theorem functional_apply (w : Word d m) (h : w.1.val < m) (a : Fin d) (φ : Sobolev.Test D)
    (u : Ambient D m) : functional w h a φ u =
      inner ℝ (u w) (φ.scalar (EuclideanSpace.single a 1)) +
        inner ℝ (u (prepend a w h)) (WeakPartial.testValue φ) := by
  change inner ℝ (φ.scalar (EuclideanSpace.single a 1)) (u w) +
    inner ℝ (WeakPartial.testValue φ) (u (prepend a w h)) = _
  rw [real_inner_comm (φ.scalar _), real_inner_comm (WeakPartial.testValue φ)]

def graph (D : Set (Space d)) (m : ℕ) : Submodule ℝ (Ambient D m) :=
  ⨅ (w : Word d m) (h : w.1.val < m) (a : Fin d) (φ : Sobolev.Test D), (functional w h a φ).ker

theorem mem_graph_iff (u : Ambient D m) : u ∈ graph D m ↔
    ∀ (w : Word d m) (h : w.1.val < m) (a : Fin d),
      HasWeakPartial D (EuclideanSpace.single a 1) (u w) (u (prepend a w h)) := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    functional_apply, WeakPartial.pairing_iff]

theorem graph_isClosed (D : Set (Space d)) (m : ℕ) : IsClosed (graph D m : Set (Ambient D m)) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun w => isClosed_iInter fun h => isClosed_iInter fun a =>
    isClosed_iInter fun φ => (functional w h a φ).isClosed_ker

instance graph_completeSpace (D : Set (Space d)) (m : ℕ) : CompleteSpace (graph D m) :=
  (graph_isClosed D m).completeSpace_coe

def scalarMap (D : Set (Space d)) (m : ℕ) : graph D m →L[ℝ] WeakPartial.Scalar D :=
  (component D m (root d m)).comp (graph D m).subtypeL

theorem norm_sq (u : graph D m) : ‖u‖ ^ 2 = ∑ w : Word d m, ‖u.val w‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u.val

theorem weakPartial (u : graph D m) (w : Word d m) (h : w.1.val < m) (a : Fin d) :
    HasWeakPartial D (EuclideanSpace.single a 1) (u.val w) (u.val (prepend a w h)) :=
  (mem_graph_iff u.val).mp u.property w h a

/-- The array is uniquely determined by its order-zero L2 class. -/
theorem scalarMap_injective (ho : IsOpen D) : Function.Injective (scalarMap D m) := by
  intro u z he
  have hroot : u.val (root d m) = z.val (root d m) := he
  have hcomp : ∀ (k : ℕ) (hk : k < m + 1) (w : Fin k → Fin d),
      u.val ⟨⟨k, hk⟩, w⟩ = z.val ⟨⟨k, hk⟩, w⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk w
      have hw : (⟨⟨0, hk⟩, w⟩ : Word d m) = root d m := by
        congr 1
        funext i
        exact Fin.elim0 i
      simpa only [hw] using hroot
    | succ k ih =>
      intro hk w
      let p : Word d m := ⟨⟨k, by omega⟩, Fin.tail w⟩
      have hp : p.1.val < m := by dsimp [p]; omega
      have hword : prepend (w 0) p hp = (⟨⟨k + 1, hk⟩, w⟩ : Word d m) := by
        simp only [prepend, p, Fin.cons_self_tail]
      have hz := weakPartial z p hp (w 0)
      have hu := weakPartial u p hp (w 0)
      have heparent : u.val p = z.val p := ih _ _
      rw [← heparent] at hz
      have ha := hu.unique hz ho
      rw [hword] at ha
      exact Lp.ext ha
  apply Subtype.ext
  apply PiLp.ext
  intro w
  exact hcomp w.1.val w.1.isLt w.2

end HotSpots.WeakArray
