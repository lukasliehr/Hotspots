import HotSpots.Regularity.Extension.WeakPartialTranslation
import HotSpots.Regularity.Extension.WeakArrayRestriction

/-! Translate every recorded derivative of a finite array. Translation is
isometric between the full translated-domain arrays. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArrayTranslation
variable {d m : ℕ} {D S : Set (Space d)}

def scalar (a : Space d) (D : Set (Space d)) :
    WeakPartial.Scalar D →ₗᵢ[ℝ] WeakPartial.Scalar (Translation.domain a D) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x + a) (Translation.preserving a D)

theorem scalar_ae (a : Space d) (f : WeakPartial.Scalar D) :
    scalar a D f =ᵐ[volume.restrict (Translation.domain a D)] (fun x => f (x + a)) :=
  Lp.coeFn_compMeasurePreserving f (Translation.preserving a D)

def ambient (a : Space d) (u : WeakArray.graph D m) : WeakArray.Ambient (Translation.domain a D) m :=
  WithLp.toLp 2 (fun w => scalar a D (u.val w))

theorem ambient_mem (a : Space d) (u : WeakArray.graph D m) : ambient a u ∈ WeakArray.graph (Translation.domain a D) m := by
  apply (WeakArray.mem_graph_iff _).mpr
  intro w hw i
  exact ((WeakArray.weakPartial u w hw i).translate a).congr
    (scalar_ae a (u.val w)).symm (scalar_ae a (u.val (WeakArray.prepend i w hw))).symm

def onArray (a : Space d) (u : WeakArray.graph D m) : WeakArray.graph (Translation.domain a D) m :=
  ⟨ambient a u, ambient_mem a u⟩

theorem onArray_component_ae (a : Space d) (u : WeakArray.graph D m) (w : WeakArray.Word d m) :
    (onArray a u).val w =ᵐ[volume.restrict (Translation.domain a D)] (fun x => u.val w (x + a)) :=
  scalar_ae a (u.val w)

theorem onArray_norm (a : Space d) (u : WeakArray.graph D m) : ‖onArray a u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WeakArray.norm_sq, WeakArray.norm_sq]
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg (fun t : ℝ => t ^ 2) ((scalar a D).norm_map (u.val w))

theorem restricted_component_ae (a : Space d) (hS : S ⊆ Translation.domain a D)
    (u : WeakArray.graph D m) (w : WeakArray.Word d m) :
    (WeakArray.restrict hS (onArray a u)).val w =ᵐ[volume.restrict S] (fun x => u.val w (x + a)) :=
  (WeakArray.restrict_component_ae hS (onArray a u) w).trans
    (ae_restrict_of_ae_restrict_of_subset hS (onArray_component_ae a u w))

end HotSpots.WeakArrayTranslation
