import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrays
import HotSpots.Regularity.DifferenceQuotients.WeakPartialRestriction
import HotSpots.Heat.Approximation.L2RestrictionOperators

/-! Restrict every finite weak derivative at once, preserving all actual
identities and contracting the exact sum-of-squares norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D U : Set (Space d)}

def restrictAmbient (hUD : U ⊆ D) (u : Ambient D m) : Ambient U m :=
  WithLp.toLp 2 (fun w => L2Restriction.restrict
    (Measure.restrict_restrict_of_subset hUD).symm (u w))

theorem restrictAmbient_ae (hUD : U ⊆ D) (u : Ambient D m) (w : Word d m) :
    restrictAmbient hUD u w =ᵐ[volume.restrict U] u w :=
  L2Restriction.restrict_ae (Measure.restrict_restrict_of_subset hUD).symm (u w)

theorem restrictAmbient_mem (hUD : U ⊆ D) (u : graph D m) : restrictAmbient hUD u.val ∈ graph U m := by
  apply (mem_graph_iff _).mpr
  intro w hw a
  exact ((weakPartial u w hw a).restrict hUD).congr
    (restrictAmbient_ae hUD u.val w).symm (restrictAmbient_ae hUD u.val (prepend a w hw)).symm

def restrict (hUD : U ⊆ D) (u : graph D m) : graph U m :=
  ⟨restrictAmbient hUD u.val, restrictAmbient_mem hUD u⟩

theorem restrict_component_ae (hUD : U ⊆ D) (u : graph D m) (w : Word d m) :
    (restrict hUD u).val w =ᵐ[volume.restrict U] u.val w := restrictAmbient_ae hUD u.val w

theorem restrict_norm_le (hUD : U ⊆ D) (u : graph D m) : ‖restrict hUD u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq]
  apply Finset.sum_le_sum
  intro w _
  exact pow_le_pow_left₀ (norm_nonneg _)
    (L2Restriction.restrict_norm_le (Measure.restrict_restrict_of_subset hUD).symm (u.val w)) 2

end HotSpots.WeakArray
