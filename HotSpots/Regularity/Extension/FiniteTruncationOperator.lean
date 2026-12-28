import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrayOrders

/-! Bounded linear truncation retains the scalar representative and all
requested lower-order weak derivatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeakArray
variable {d m M : ℕ} {D : Set (Space d)}

def truncateAmbientL (h : m ≤ M) (D : Set (Space d)) : Ambient D M →L[ℝ] Ambient D m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word d m => WeakPartial.Scalar D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun w => component D M (raiseWord h w))

def truncateL (h : m ≤ M) : graph D M →L[ℝ] graph D m :=
  ((truncateAmbientL h D).comp (graph D M).subtypeL).codRestrict _
    (fun u => (truncate h u).property)

theorem truncateL_apply (h : m ≤ M) (u : graph D M) : truncateL h u = truncate h u := rfl

theorem truncateL_scalar (h : m ≤ M) (u : graph D M) :
    scalarMap D m (truncateL h u) = scalarMap D M u := rfl

end HotSpots.WeakArray
