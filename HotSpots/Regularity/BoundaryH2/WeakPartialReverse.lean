import HotSpots.Regularity.DifferenceQuotients.WeakTestDerivatives

/-! A known mixed derivative gives the reversed mixed derivative itself,
not merely uniqueness conditional on its existence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D : Set (Space d)} {v w : Space d} {f g h k : Space d → ℝ}

theorem reverse_mixed (hfg : HasWeakPartial D v f g) (hfh : HasWeakPartial D w f h)
    (hhk : HasWeakPartial D v h k) : HasWeakPartial D w g k := by
  refine ⟨hfg.2.1, hhk.2.1, ?_⟩
  intro φ
  have h₁ : (∫ x in D, f x * (φ.direction w).direction v x) =
      -(∫ x in D, g x * φ.direction w x) := hfg.2.2 (φ.direction w)
  have h₂ : (∫ x in D, f x * (φ.direction v).direction w x) =
      -(∫ x in D, h x * φ.direction v x) := hfh.2.2 (φ.direction v)
  have h₃ : (∫ x in D, h x * φ.direction v x) = -(∫ x in D, k x * φ x) := hhk.2.2 φ
  have he : (∫ x in D, f x * (φ.direction w).direction v x) =
      ∫ x in D, f x * (φ.direction v).direction w x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun z => f x * z) (φ.direction_commute w v x)
  change (∫ x in D, g x * φ.direction w x) = _
  linarith only [h₁, h₂, h₃, he]

end HotSpots.HasWeakPartial
