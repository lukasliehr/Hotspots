import HotSpots.Regularity.DifferenceQuotients.WeakTestDerivatives
import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrays

/-! Successive weak partial derivatives commute by differentiating compact tests. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D : Set (Space d)} {v w : Space d} {f g h k l : Space d → ℝ}

theorem commute (ho : IsOpen D)
    (hfg : HasWeakPartial D v f g) (hfh : HasWeakPartial D w f h)
    (hgk : HasWeakPartial D w g k) (hhl : HasWeakPartial D v h l) :
    k =ᵐ[volume.restrict D] l := by
  apply WeakPartial.ae_eq_of_test_integrals ho hgk.2.1 hhl.2.1
  intro φ
  have h₁ : (∫ x in D, f x * (φ.direction w).direction v x) =
      -(∫ x in D, g x * φ.direction w x) := hfg.2.2 (φ.direction w)
  have h₂ : (∫ x in D, g x * φ.direction w x) = -(∫ x in D, k x * φ x) := hgk.2.2 φ
  have h₃ : (∫ x in D, f x * (φ.direction v).direction w x) =
      -(∫ x in D, h x * φ.direction v x) := hfh.2.2 (φ.direction v)
  have h₄ : (∫ x in D, h x * φ.direction v x) = -(∫ x in D, l x * φ x) := hhl.2.2 φ
  have he : (∫ x in D, f x * (φ.direction w).direction v x) =
      ∫ x in D, f x * (φ.direction v).direction w x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun z => f x * z) (φ.direction_commute w v x)
  linarith only [h₁, h₂, h₃, h₄, he]

end HotSpots.HasWeakPartial

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

theorem commute_two (ho : IsOpen D) (u : graph D m) (a b : Fin d) (w : Word d m)
    (hw : w.1.val + 2 ≤ m) :
    u.val (prepend a (prepend b w (by omega)) (by simp only [prepend]; omega)) =
      u.val (prepend b (prepend a w (by omega)) (by simp only [prepend]; omega)) := by
  apply Lp.ext
  exact HasWeakPartial.commute ho
    (weakPartial u w (by omega) b) (weakPartial u w (by omega) a)
    (weakPartial u (prepend b w (by omega)) (by simp only [prepend]; omega) a)
    (weakPartial u (prepend a w (by omega)) (by simp only [prepend]; omega) b)

end HotSpots.WeakArray
