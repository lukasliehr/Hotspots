import HotSpots.Regularity.Extension.BoxCkExtension

/-! The finite C^k extension applies to any stronger finite Sobolev order. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeakArray
variable {d k m : ℕ} {D S : Set (Space d)}

def CkExtensionData.higherOrder (E : CkExtensionData D S k) (h : d + k ≤ m) :
    CkExtensionData D S k m where
  value := E.value.comp (truncateL h).toLinearMap
  regular u := E.regular (truncateL h u)
  agreement u := E.agreement (truncateL h u)
  bound := E.bound * ‖truncateL (D := D) h‖
  bound_nonneg := mul_nonneg E.bound_nonneg (norm_nonneg (truncateL (D := D) h))
  derivative_bound u w hw x :=
    (E.derivative_bound (truncateL h u) w hw x).trans (by
      calc E.bound * ‖truncateL h u‖ ≤ E.bound * (‖truncateL (D := D) h‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((truncateL h).le_opNorm u) E.bound_nonneg
        _ = (E.bound * ‖truncateL (D := D) h‖) * ‖u‖ := (mul_assoc _ _ _).symm)
  compact u := E.compact (truncateL h u)

end HotSpots.WeakArray

namespace HotSpots.Rectangles
variable {d n k m : ℕ} {r R : ℝ}

theorem halfBox_ck_extension_of_order (hr : 0 < r) (hrR : r < R) (hm : n + 1 + k ≤ m) :
    Nonempty (WeakArray.CkExtensionData (halfBox n R) (halfBox n r) k m) := by
  obtain ⟨E⟩ := halfBox_ck_extension (k := k) hr hrR
  exact ⟨E.higherOrder hm⟩

theorem fullBox_ck_extension_of_order (hrR : r < R) (hm : d + k ≤ m) :
    Nonempty (WeakArray.CkExtensionData (fullBox d R) (fullBox d r) k m) := by
  obtain ⟨E⟩ := fullBox_ck_extension (d := d) (k := k) hrR
  exact ⟨E.higherOrder hm⟩

end HotSpots.Rectangles
