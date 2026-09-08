import HotSpots.Foundations.GraphShearFinite
import Mathlib.Analysis.Normed.Operator.Banach

/-! Finite triangular pullback is a bounded linear map on the actual complete
array spaces. Its bound applies to the entire domain, up to the flat face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.GraphShear
variable {n m : ℕ} {O : Set (Space (n + 1))} {γ : Space n → ℝ}

theorem exists_array (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : ∃ v : WeakArray.graph (map γ ⁻¹' O) m,
      WeakArray.scalarMap (map γ ⁻¹' O) m v = scalar hγ.continuous O (WeakArray.scalarMap O m u) :=
  (WeakArray.hasOrder_iff_array (ho.preimage (homeomorph hγ.continuous).continuous) _).mp
    (hasOrder_scalar hγ ho hb (WeakArray.hasOrder_scalar u))

def onArray (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : WeakArray.graph (map γ ⁻¹' O) m :=
  Classical.choose (exists_array hγ ho hb u)

theorem onArray_scalar (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : WeakArray.scalarMap (map γ ⁻¹' O) m (onArray hγ ho hb u) =
      scalar hγ.continuous O (WeakArray.scalarMap O m u) :=
  Classical.choose_spec (exists_array hγ ho hb u)

def arrayLinear (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O) :
    WeakArray.graph O m →ₗ[ℝ] WeakArray.graph (map γ ⁻¹' O) m where
  toFun := onArray hγ ho hb
  map_add' u v := by
    apply WeakArray.scalarMap_injective (D := map γ ⁻¹' O) (ho.preimage (homeomorph hγ.continuous).continuous)
    rw [map_add, onArray_scalar, onArray_scalar, onArray_scalar, map_add, map_add]
  map_smul' c u := by
    apply WeakArray.scalarMap_injective (D := map γ ⁻¹' O) (ho.preimage (homeomorph hγ.continuous).continuous)
    change WeakArray.scalarMap (map γ ⁻¹' O) m (onArray hγ ho hb (c • u)) =
      WeakArray.scalarMap (map γ ⁻¹' O) m (c • onArray hγ ho hb u)
    simp only [onArray_scalar, map_smul]

def arrayMap (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O) :
    WeakArray.graph O m →L[ℝ] WeakArray.graph (map γ ⁻¹' O) m :=
  ContinuousLinearMap.ofSeqClosedGraph (g := arrayLinear hγ ho hb) (by
    intro u x y hx hy
    apply WeakArray.scalarMap_injective (D := map γ ⁻¹' O) (ho.preimage (homeomorph hγ.continuous).continuous)
    change WeakArray.scalarMap (map γ ⁻¹' O) m y = WeakArray.scalarMap (map γ ⁻¹' O) m (onArray hγ ho hb x)
    rw [onArray_scalar]
    have ht := ((WeakArray.scalarMap (map γ ⁻¹' O) m).continuous.tendsto y).comp hy
    have hs := ((scalar hγ.continuous O).continuous.tendsto (WeakArray.scalarMap O m x)).comp
      (((WeakArray.scalarMap O m).continuous.tendsto x).comp hx)
    have he : Tendsto (fun j => scalar hγ.continuous O (WeakArray.scalarMap O m (u j))) atTop
        (𝓝 (WeakArray.scalarMap (map γ ⁻¹' O) m y)) := by
      change Tendsto (fun j => WeakArray.scalarMap (map γ ⁻¹' O) m (onArray hγ ho hb (u j))) atTop
        (𝓝 (WeakArray.scalarMap (map γ ⁻¹' O) m y)) at ht
      simpa only [onArray_scalar] using ht
    exact tendsto_nhds_unique he hs)

theorem arrayMap_scalar (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (u : WeakArray.graph O m) : WeakArray.scalarMap (map γ ⁻¹' O) m (arrayMap hγ ho hb u) =
      scalar hγ.continuous O (WeakArray.scalarMap O m u) := onArray_scalar hγ ho hb u

theorem arrayMap_norm_bound (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WeakArray.graph O m, ‖arrayMap hγ ho hb u‖ ≤ C * ‖u‖ :=
  ⟨‖arrayMap (m := m) hγ ho hb‖, norm_nonneg (arrayMap (m := m) hγ ho hb), fun u => (arrayMap hγ ho hb).le_opNorm u⟩

end HotSpots.GraphShear
