import HotSpots.Regularity.DifferenceQuotients.IteratedWeakTests
import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrays

/-! Actual compact smooth functions give finite arrays of their iterated
ordinary coordinate derivatives. Uniqueness identifies all derivative classes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Sobolev.Test
variable {d : ℕ} {D : Set (Space d)}

theorem iterate_direction (φ : Sobolev.Test D) (a : Fin d) (w : List (Fin d)) :
    (φ.iterateDirections w).direction (EuclideanSpace.single a 1) =
      (φ.direction (EuclideanSpace.single a 1)).iterateDirections w := by
  induction w generalizing φ with
  | nil => rfl
  | cons b w ih =>
    simp only [iterateDirections_cons]
    rw [ih, direction_commute_eq]

end HotSpots.Sobolev.Test

namespace HotSpots.SmoothWeakArray
variable {d m : ℕ} {D : Set (Space d)}

abbrev Test (d : ℕ) := Sobolev.Test (univ : Set (Space d))

def component (φ : Test d) (w : WeakArray.Word d m) : Test d :=
  φ.iterateDirections (List.ofFn w.2)

theorem component_root (φ : Test d) : component φ (WeakArray.root d m) = φ := by
  simp [component, WeakArray.root, Sobolev.Test.iterateDirections_nil]

theorem component_prepend (φ : Test d) (w : WeakArray.Word d m) (hw : w.1.val < m) (a : Fin d) :
    component φ (WeakArray.prepend a w hw) = (component φ w).direction (EuclideanSpace.single a 1) := by
  simp only [component, WeakArray.prepend, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    Sobolev.Test.iterateDirections_cons]
  exact (φ.iterate_direction a (List.ofFn w.2)).symm

def scalar (D : Set (Space d)) (φ : Test d) : WeakPartial.Scalar D :=
  (test_memLp φ.smooth φ.compact).toLp φ

theorem scalar_ae (φ : Test d) : scalar D φ =ᵐ[volume.restrict D] φ :=
  (test_memLp φ.smooth φ.compact).coeFn_toLp

def ambient (D : Set (Space d)) (m : ℕ) (φ : Test d) : WeakArray.Ambient D m :=
  WithLp.toLp 2 (fun w => scalar D (component φ w))

theorem ambient_mem (φ : Test d) : ambient D m φ ∈ WeakArray.graph D m := by
  apply (WeakArray.mem_graph_iff _).mpr
  intro w hw a
  have hf := (hasH1Gradient_test (K := D) (component φ w).smooth (component φ w).compact).weakPartial
    (EuclideanSpace.single a 1)
  apply hf.congr (scalar_ae (component φ w)).symm
  filter_upwards [scalar_ae (D := D) (component φ (WeakArray.prepend a w hw))] with x hx
  change inner ℝ (gradient (component φ w) x) (EuclideanSpace.single a 1) =
    scalar D (component φ (WeakArray.prepend a w hw)) x
  rw [hx, component_prepend]
  exact inner_gradient_left

def onArray (D : Set (Space d)) (m : ℕ) (φ : Test d) : WeakArray.graph D m :=
  ⟨ambient D m φ, ambient_mem φ⟩

theorem onArray_component_ae (φ : Test d) (w : WeakArray.Word d m) :
    (onArray D m φ).val w =ᵐ[volume.restrict D] component φ w := scalar_ae (component φ w)

theorem onArray_scalar_ae (φ : Test d) : WeakArray.scalarMap D m (onArray D m φ) =ᵐ[volume.restrict D] φ := by
  change (onArray D m φ).val (WeakArray.root d m) =ᵐ[volume.restrict D] φ
  simpa only [component_root] using! onArray_component_ae (D := D) φ (WeakArray.root d m)

theorem eq_of_scalar_ae (ho : IsOpen D) (u : WeakArray.graph D m) (φ : Test d)
    (hu : WeakArray.scalarMap D m u =ᵐ[volume.restrict D] φ) : u = onArray D m φ :=
  WeakArray.scalarMap_injective ho (Lp.ext (hu.trans (onArray_scalar_ae φ).symm))

end HotSpots.SmoothWeakArray
