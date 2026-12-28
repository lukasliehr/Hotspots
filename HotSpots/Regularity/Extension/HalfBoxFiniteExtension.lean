import HotSpots.Regularity.Extension.AxialFiniteExtension
import HotSpots.Regularity.Extension.HalfBoxAxisSwap

/-! Bounded finite reflection extension on the literal last-coordinate half
boxes, preserving the original scalar class on the smaller half box. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.FiniteReflection
open Rectangles
variable {n m : ℕ} {r R : ℝ}

def halfExtension (hr : 0 < r) (hrR : r < R) :
    WeakArray.graph (halfBox n R) m →L[ℝ] WeakArray.graph (extendedBox n (negativeEdge m r) r) m :=
  (WeakArrayPermutation.arrayTo (axisSwap n) (axisSwap_extendedBox n (negativeEdge m r) r) m).comp
    ((axialExtension hr hrR).comp (WeakArrayPermutation.arrayTo (axisSwap n) (axisSwap_halfBox n R) m))

theorem halfExtension_apply (hr : 0 < r) (hrR : r < R) (u : WeakArray.graph (halfBox n R) m) :
    halfExtension hr hrR u =
      WeakArrayPermutation.arrayTo (axisSwap n) (axisSwap_extendedBox n (negativeEdge m r) r) m
        (axialExtension hr hrR (WeakArrayPermutation.arrayTo (axisSwap n) (axisSwap_halfBox n R) m u)) := rfl

theorem halfExtension_scalar_right (hr : 0 < r) (hrR : r < R) (u : WeakArray.graph (halfBox n R) m) :
    (fun x : Space (n + 1) => (halfExtension (n := n) (m := m) hr hrR u).val (WeakArray.root (n + 1) m) x)
      =ᵐ[volume.restrict (halfBox n r)] fun x => u.val (WeakArray.root (n + 1) m) x := by
  simp only [halfExtension_apply]
  let z := WeakArrayPermutation.arrayTo (axisSwap n) (axisSwap_halfBox n R) m u
  let v := axialExtension hr hrR z
  have h₁ := ae_restrict_of_ae_restrict_of_subset (halfBox_subset_extended (negativeEdge_neg m hr).le)
    (WeakArrayPermutation.arrayTo_scalar_ae (axisSwap n) (axisSwap_extendedBox n (negativeEdge m r) r) v)
  have h₂ := Orthogonal.congr_ae_to (permute (axisSwap n)) (axisSwap_axialBox n r)
    (axialExtension_component_right hr hrR z (WeakArray.root (n + 1) m))
  have h₃ := Orthogonal.congr_ae_to (permute (axisSwap n)) (axisSwap_axialBox n R)
    (WeakArrayPermutation.arrayTo_scalar_ae (axisSwap n) (axisSwap_halfBox n R) u)
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  have h₃' := ae_restrict_of_ae_restrict_of_subset hsub h₃
  filter_upwards [h₁, h₂, h₃'] with x h1 h2 h3
  have hlast : WeakArray.scalarMap (axialBox n R) m z (permute (axisSwap n) x) =
      u.val (WeakArray.root (n + 1) m) x := by
    simpa only [permute_axisSwap_twice] using! h3
  exact h1.trans (h2.trans hlast)

theorem halfExtension_norm_bound (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakArray.graph (halfBox n R) m, ‖halfExtension hr hrR u‖ ≤ C * ‖u‖ :=
  ⟨‖halfExtension (n := n) (m := m) hr hrR‖,
    norm_nonneg (halfExtension (n := n) (m := m) hr hrR), fun u => (halfExtension hr hrR).le_opNorm u⟩

end HotSpots.FiniteReflection
