import HotSpots.Regularity.Extension.FiniteVolumePullback
import Mathlib.Analysis.Normed.Operator.Banach

/-! Finite smooth volume preserving pullback is a bounded linear map on the actual complete
array spaces. Its bound applies to the entire domain, up to the flat face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.VolumePullback
variable {d m : ℕ} {O : Set (Space d)}

theorem exists_array (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T) (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : ∃ v : WeakArray.graph (T ⁻¹' O) m,
      WeakArray.scalarMap (T ⁻¹' O) m v = scalar T hp O (WeakArray.scalarMap O m u) :=
  (WeakArray.hasOrder_iff_array (ho.preimage T.continuous) _).mp
    (hasOrder_scalar T hT hp ho hb (WeakArray.hasOrder_scalar u))

def onArray (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T) (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : WeakArray.graph (T ⁻¹' O) m :=
  Classical.choose (exists_array T hT hp ho hb u)

theorem onArray_scalar (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T) (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : WeakArray.scalarMap (T ⁻¹' O) m (onArray T hT hp ho hb u) =
      scalar T hp O (WeakArray.scalarMap O m u) :=
  Classical.choose_spec (exists_array T hT hp ho hb u)

def arrayLinear (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T) (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O) :
    WeakArray.graph O m →ₗ[ℝ] WeakArray.graph (T ⁻¹' O) m where
  toFun := onArray T hT hp ho hb
  map_add' u v := by
    apply WeakArray.scalarMap_injective (D := T ⁻¹' O) (ho.preimage T.continuous)
    rw [map_add, onArray_scalar, onArray_scalar, onArray_scalar, map_add, map_add]
  map_smul' c u := by
    apply WeakArray.scalarMap_injective (D := T ⁻¹' O) (ho.preimage T.continuous)
    change WeakArray.scalarMap (T ⁻¹' O) m (onArray T hT hp ho hb (c • u)) =
      WeakArray.scalarMap (T ⁻¹' O) m (c • onArray T hT hp ho hb u)
    simp only [onArray_scalar, map_smul]

def arrayMap (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T) (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O) :
    WeakArray.graph O m →L[ℝ] WeakArray.graph (T ⁻¹' O) m :=
  ContinuousLinearMap.ofSeqClosedGraph (g := arrayLinear T hT hp ho hb) (by
    intro u x y hx hy
    apply WeakArray.scalarMap_injective (D := T ⁻¹' O) (ho.preimage T.continuous)
    change WeakArray.scalarMap (T ⁻¹' O) m y = WeakArray.scalarMap (T ⁻¹' O) m (onArray T hT hp ho hb x)
    rw [onArray_scalar]
    have ht := ((WeakArray.scalarMap (T ⁻¹' O) m).continuous.tendsto y).comp hy
    have hs := ((scalar T hp O).continuous.tendsto (WeakArray.scalarMap O m x)).comp
      (((WeakArray.scalarMap O m).continuous.tendsto x).comp hx)
    have he : Tendsto (fun j => scalar T hp O (WeakArray.scalarMap O m (u j))) atTop
        (𝓝 (WeakArray.scalarMap (T ⁻¹' O) m y)) := by
      change Tendsto (fun j => WeakArray.scalarMap (T ⁻¹' O) m (onArray T hT hp ho hb (u j))) atTop
        (𝓝 (WeakArray.scalarMap (T ⁻¹' O) m y)) at ht
      simpa only [onArray_scalar] using ht
    exact tendsto_nhds_unique he hs)

theorem arrayMap_scalar (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T) (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : WeakArray.scalarMap (T ⁻¹' O) m (arrayMap T hT hp ho hb u) =
      scalar T hp O (WeakArray.scalarMap O m u) := onArray_scalar T hT hp ho hb u

theorem arrayMap_norm_bound (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T) (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakArray.graph O m, ‖arrayMap T hT hp ho hb u‖ ≤ C * ‖u‖ :=
  ⟨‖arrayMap (m := m) T hT hp ho hb‖, norm_nonneg (arrayMap (m := m) T hT hp ho hb), fun u => (arrayMap T hT hp ho hb).le_opNorm u⟩

end HotSpots.VolumePullback
