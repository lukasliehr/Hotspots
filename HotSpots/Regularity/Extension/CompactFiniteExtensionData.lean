import HotSpots.Regularity.Extension.FiniteZeroExtension

/-! A bounded linear finite-array extension with an actual fixed compact
support and an almost-everywhere restriction identity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d : ℕ}

structure CompactExtensionData (D S : Set (Space d)) (m : ℕ) where
  operator : graph D m →L[ℝ] graph (univ : Set (Space d)) m
  support : Set (Space d)
  support_compact : IsCompact support
  agreement : ∀ u, scalarMap univ m (operator u) =ᵐ[volume.restrict S] scalarMap D m u
  vanishes : ∀ u, ∀ᵐ x ∂volume.restrict univ, x ∉ support → scalarMap univ m (operator u) x = 0

theorem CompactExtensionData.norm_bound {D S : Set (Space d)} {m : ℕ} (E : CompactExtensionData D S m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖E.operator u‖ ≤ C * ‖u‖ :=
  ⟨‖E.operator‖, norm_nonneg E.operator, fun u => E.operator.le_opNorm u⟩

theorem CompactExtensionData.derivatives_vanish {D S : Set (Space d)} {m : ℕ}
    (E : CompactExtensionData D S m) (u : graph D m) (w : Word d m) :
    ∀ᵐ x ∂volume.restrict univ, x ∉ E.support → (E.operator u).val w x = 0 :=
  component_zero_off_support isOpen_univ E.support_compact.isClosed (E.operator u) (E.vanishes u) w

end HotSpots.WeakArray
