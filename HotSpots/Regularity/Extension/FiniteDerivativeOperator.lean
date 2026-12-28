import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrayOrders
import HotSpots.Regularity.Extension.SmoothWeakArray

/-! Taking a coordinate derivative is bounded and linear on finite weak
arrays, and agrees exactly with differentiating an actual smooth function. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

def derivativeAmbientL (a : Fin d) (D : Set (Space d)) (m : ℕ) : Ambient D (m + 1) →L[ℝ] Ambient D m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word d m => WeakPartial.Scalar D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun w => component D (m + 1) (prepend a (raiseWord (Nat.le_succ m) w) w.1.isLt))

def derivativeL (ho : IsOpen D) (a : Fin d) : graph D (m + 1) →L[ℝ] graph D m :=
  ((derivativeAmbientL a D m).comp (graph D (m + 1)).subtypeL).codRestrict _
    (fun u => (derivativeArray ho a u).property)

theorem derivativeL_apply (ho : IsOpen D) (a : Fin d) (u : graph D (m + 1)) :
    derivativeL ho a u = derivativeArray ho a u := rfl

theorem derivativeL_smooth (ho : IsOpen D) (a : Fin d) (φ : SmoothWeakArray.Test d) :
    derivativeL ho a (SmoothWeakArray.onArray D (m + 1) φ) =
      SmoothWeakArray.onArray D m (φ.direction (EuclideanSpace.single a 1)) := by
  apply SmoothWeakArray.eq_of_scalar_ae ho
  change (SmoothWeakArray.onArray D (m + 1) φ).val
    (prepend a (root d (m + 1)) (by change 0 < m + 1; omega)) =ᵐ[volume.restrict D] _
  simpa only [SmoothWeakArray.component_prepend, SmoothWeakArray.component_root] using!
    SmoothWeakArray.onArray_component_ae (D := D) φ
      (prepend a (root d (m + 1)) (by change 0 < m + 1; omega))

end HotSpots.WeakArray
