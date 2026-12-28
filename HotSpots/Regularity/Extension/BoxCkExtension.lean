import HotSpots.Regularity.Extension.FiniteCkExtensionData
import HotSpots.Regularity.Extension.BoxCompactFiniteExtension

/-! Actual bounded linear C^k extension from literal smaller half boxes and
interior boxes, with the elementary H^(d+k) bound. -/
noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Rectangles
variable {d n k : ℕ} {r R : ℝ}

theorem halfBox_ck_extension (hr : 0 < r) (hrR : r < R) :
    Nonempty (WeakArray.CkExtensionData (halfBox n R) (halfBox n r) k) := by
  obtain ⟨E⟩ := halfBox_compact_extension (n := n) (m := n + 1 + k) hr hrR
  exact E.exists_ck k

theorem fullBox_ck_extension (hrR : r < R) :
    Nonempty (WeakArray.CkExtensionData (fullBox d R) (fullBox d r) k) := by
  obtain ⟨E⟩ := fullBox_compact_extension (d := d) (m := d + k) hrR
  exact E.exists_ck k

end HotSpots.Rectangles
