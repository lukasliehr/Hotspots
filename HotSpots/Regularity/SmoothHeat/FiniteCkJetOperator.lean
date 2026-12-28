import HotSpots.Regularity.Extension.FiniteCkExtensionData
import HotSpots.Regularity.SmoothHeat.IteratedPartialAlgebra

/-! Every ordinary coordinate jet of the constructed Ck extension is a
bounded linear evaluation on the actual weak-array space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeakArray
variable {d k m : ℕ} {D S : Set (Space d)}

def CkExtensionData.jetLinear (E : CkExtensionData D S k m)
    (w : List (Fin d)) (hw : w.length ≤ k) : graph D m →ₗ[ℝ] (Space d → ℝ) where
  toFun u := iteratedPartial (E.value u) w
  map_add' u v := by
    rw [map_add]
    exact iteratedPartial_add (E.regular u) (E.regular v) w hw
  map_smul' c u := by
    change iteratedPartial (E.value (c • u)) w = c • iteratedPartial (E.value u) w
    rw [map_smul]
    exact iteratedPartial_smul (E.regular u) c w hw

def CkExtensionData.jetEval (E : CkExtensionData D S k m)
    (w : List (Fin d)) (hw : w.length ≤ k) (x : Space d) : graph D m →L[ℝ] ℝ :=
  ((LinearMap.proj x).comp (E.jetLinear w hw)).mkContinuous E.bound
    (fun u => E.derivative_bound u w hw x)

theorem CkExtensionData.jetEval_apply (E : CkExtensionData D S k m)
    (w : List (Fin d)) (hw : w.length ≤ k) (x : Space d) (u : graph D m) :
    E.jetEval w hw x u = iteratedPartial (E.value u) w x := rfl

theorem CkExtensionData.jetEval_sub_bound (E : CkExtensionData D S k m)
    (w : List (Fin d)) (hw : w.length ≤ k) (x : Space d) (u v : graph D m) :
    ‖E.jetEval w hw x u - E.jetEval w hw x v‖ ≤ E.bound * ‖u - v‖ := by
  rw [← map_sub]
  exact E.derivative_bound (u - v) w hw x

theorem CkExtensionData.jetEval_contDiff (E : CkExtensionData D S k m)
    (w : List (Fin d)) {j : ℕ} (hw : w.length + j ≤ k) (u : graph D m) :
    ContDiff ℝ j (fun x => E.jetEval w (by omega) x u) :=
  iteratedPartial_contDiff (E.regular u) w hw

theorem CkExtensionData.jetEval_direction (E : CkExtensionData D S k m)
    (w : List (Fin d)) (hw : w.length + 1 ≤ k) (i : Fin d) (x : Space d) (u : graph D m) :
    fderiv ℝ (fun y => E.jetEval w (by omega) y u) x (EuclideanSpace.single i 1) =
      E.jetEval (w ++ [i]) (by simpa using hw) x u := by
  change fderiv ℝ (iteratedPartial (E.value u) w) x (EuclideanSpace.single i 1) =
    iteratedPartial (E.value u) (w ++ [i]) x
  rw [iteratedPartial_append_single]

end HotSpots.WeakArray
