import HotSpots.Regularity.Extension.FiniteReflectionLimit
import HotSpots.Regularity.Extension.AxialBoxDensity

/-! Actual bounded linear finite-order extension from a larger positive box,
with every derivative preserved on the smaller positive box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteReflection
open Cylinder Rectangles
variable {n m : ℕ} {r R : ℝ}

def negativeEdge (m : ℕ) (r : ℝ) : ℝ := -r / ((m : ℝ) + 1)

theorem negativeEdge_neg (m : ℕ) (hr : 0 < r) : negativeEdge m r < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos hr) (by positivity)

theorem samples_in_positive (j : Fin m) :
    slab (negativeEdge m r) 0 (fullBox n r) ⊆ AxialScaling.linear n (node j) ⁻¹' axialBox n r := by
  intro x hx
  change (Cylinder.coordinate n (AxialScaling.linear n (node j) x)).1 ∈ Ioo 0 r ∧
    (Cylinder.coordinate n (AxialScaling.linear n (node j) x)).2 ∈ fullBox n r
  rw [AxialScaling.coordinate_linear]
  refine ⟨⟨mul_pos_of_neg_of_neg (node_neg j) hx.1.2, ?_⟩, hx.2⟩
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hl : -r < (Cylinder.coordinate n x).1 * ((m : ℝ) + 1) :=
    (div_lt_iff₀ hp).mp hx.1.1
  have hj : (j.val : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ j.isLt.le
  dsimp only [node]
  nlinarith [hx.1.2]

def axialExtension (hr : 0 < r) (hrR : r < R) :
    WeakArray.graph (axialBox n R) m →L[ℝ]
      WeakArray.graph (slab (negativeEdge m r) r (fullBox n r)) m :=
  localExtension (negativeEdge_neg m hr) hr (box_open _ _) (box_bounded _ _) (box_convex _ _)
    (box_nonempty (fun _ => by linarith)) samples_in_positive (axialBox_subset hrR.le)
    (axialBox_finite_density hrR)

theorem axialExtension_component_right (hr : 0 < r) (hrR : r < R)
    (u : WeakArray.graph (axialBox n R) m) (w : WeakArray.Word (n + 1) m) :
    (axialExtension hr hrR u).val w =ᵐ[volume.restrict (axialBox n r)] u.val w :=
  localExtension_component_right (negativeEdge_neg m hr) hr (box_open _ _) (box_bounded _ _) (box_convex _ _)
    (box_nonempty (fun _ => by linarith)) samples_in_positive (axialBox_subset hrR.le)
    (axialBox_finite_density hrR) u w

theorem axialExtension_norm_bound (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakArray.graph (axialBox n R) m, ‖axialExtension hr hrR u‖ ≤ C * ‖u‖ :=
  ⟨‖axialExtension (n := n) (m := m) hr hrR‖,
    norm_nonneg (axialExtension (n := n) (m := m) hr hrR), fun u => (axialExtension hr hrR).le_opNorm u⟩

theorem axialExtension_restrict (hr : 0 < r) (hrR : r < R) (u : WeakArray.graph (axialBox n R) m) :
    WeakArray.restrict (slab_mono (negativeEdge_neg m hr).le le_rfl) (axialExtension hr hrR u) =
      WeakArray.restrict (axialBox_subset hrR.le) u := by
  apply Subtype.ext
  apply PiLp.ext
  intro w
  apply Lp.ext
  exact (WeakArray.restrict_component_ae _ (axialExtension hr hrR u) w).trans
    ((axialExtension_component_right hr hrR u w).trans (WeakArray.restrict_component_ae _ u w).symm)

end HotSpots.FiniteReflection
