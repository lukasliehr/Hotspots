import HotSpots.Regularity.DifferenceQuotients.FiniteWeakCutoff
import Mathlib.Analysis.Normed.Operator.Banach

/-! The actual finite weak cutoff map is linear and bounded. Closedness follows
from the original scalar multiplication identity and weak-array uniqueness. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.SmoothCutoff
variable {d m : ℕ} {D : Set (Space d)}

def onArray (ho : IsOpen D) (η : Coefficient d) (u : WeakArray.graph D m) : WeakArray.graph D m :=
  Classical.choose (exists_array ho η u)

theorem onArray_scalar (ho : IsOpen D) (η : Coefficient d) (u : WeakArray.graph D m) :
    WeakArray.scalarMap D m (onArray ho η u) = multiply D η (WeakArray.scalarMap D m u) :=
  Classical.choose_spec (exists_array ho η u)

def arrayLinear (ho : IsOpen D) (η : Coefficient d) : WeakArray.graph D m →ₗ[ℝ] WeakArray.graph D m where
  toFun := onArray ho η
  map_add' u v := by
    apply WeakArray.scalarMap_injective ho
    rw [map_add, onArray_scalar, onArray_scalar, onArray_scalar, map_add, map_add]
  map_smul' c u := by
    apply WeakArray.scalarMap_injective ho
    rw [map_smul, onArray_scalar, onArray_scalar, map_smul, map_smul]
    rfl

def arrayMap (ho : IsOpen D) (η : Coefficient d) : WeakArray.graph D m →L[ℝ] WeakArray.graph D m :=
  ContinuousLinearMap.ofSeqClosedGraph (g := arrayLinear ho η) (by
    intro u x y hx hy
    apply WeakArray.scalarMap_injective ho
    change WeakArray.scalarMap D m y = WeakArray.scalarMap D m (onArray ho η x)
    rw [onArray_scalar]
    have ht := ((WeakArray.scalarMap D m).continuous.tendsto y).comp hy
    have hs := ((multiply D η).continuous.tendsto (WeakArray.scalarMap D m x)).comp
      (((WeakArray.scalarMap D m).continuous.tendsto x).comp hx)
    have he : Tendsto (fun j => multiply D η (WeakArray.scalarMap D m (u j))) atTop
        (𝓝 (WeakArray.scalarMap D m y)) := by
      change Tendsto (fun j => WeakArray.scalarMap D m (onArray ho η (u j))) atTop
        (𝓝 (WeakArray.scalarMap D m y)) at ht
      simpa only [onArray_scalar] using ht
    exact tendsto_nhds_unique he hs)

theorem arrayMap_scalar (ho : IsOpen D) (η : Coefficient d) (u : WeakArray.graph D m) :
    WeakArray.scalarMap D m (arrayMap ho η u) = multiply D η (WeakArray.scalarMap D m u) :=
  onArray_scalar ho η u

theorem arrayMap_norm_bound (ho : IsOpen D) (η : Coefficient d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakArray.graph D m, ‖arrayMap ho η u‖ ≤ C * ‖u‖ :=
  ⟨‖arrayMap (m := m) ho η‖, norm_nonneg (arrayMap (m := m) ho η), fun u => (arrayMap ho η).le_opNorm u⟩

end HotSpots.SmoothCutoff
