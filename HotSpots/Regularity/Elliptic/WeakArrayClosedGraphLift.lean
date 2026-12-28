import HotSpots.Regularity.Elliptic.RawWeakOrder
import Mathlib.Analysis.Normed.Operator.Banach

/-! A scalar operator whose values have actual finite weak arrays has a
unique bounded lift. The estimate follows from completeness and uniqueness. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakArray
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {d m : ℕ} {D : Set (Space d)}

def liftValue (L : X →L[ℝ] WeakPartial.Scalar D)
    (h : ∀ x, ∃ u : graph D m, scalarMap D m u = L x) (x : X) : graph D m :=
  Classical.choose (h x)

theorem liftValue_scalar (L : X →L[ℝ] WeakPartial.Scalar D)
    (h : ∀ x, ∃ u : graph D m, scalarMap D m u = L x) (x : X) :
    scalarMap D m (liftValue L h x) = L x := Classical.choose_spec (h x)

def liftLinear (ho : IsOpen D) (L : X →L[ℝ] WeakPartial.Scalar D)
    (h : ∀ x, ∃ u : graph D m, scalarMap D m u = L x) : X →ₗ[ℝ] graph D m where
  toFun := liftValue L h
  map_add' x y := by
    apply scalarMap_injective ho
    rw [map_add, liftValue_scalar, liftValue_scalar, liftValue_scalar, map_add]
  map_smul' c x := by
    apply scalarMap_injective ho
    change scalarMap D m (liftValue L h (c • x)) = scalarMap D m (c • liftValue L h x)
    simp only [liftValue_scalar, map_smul]

theorem liftLinear_scalar (ho : IsOpen D) (L : X →L[ℝ] WeakPartial.Scalar D)
    (h : ∀ x, ∃ u : graph D m, scalarMap D m u = L x) (x : X) :
    scalarMap D m (liftLinear ho L h x) = L x := Classical.choose_spec (h x)

def liftL (ho : IsOpen D) (L : X →L[ℝ] WeakPartial.Scalar D)
    (h : ∀ x, ∃ u : graph D m, scalarMap D m u = L x) : X →L[ℝ] graph D m :=
  ContinuousLinearMap.ofSeqClosedGraph (g := liftLinear ho L h) (by
    intro u x y hx hy
    apply scalarMap_injective ho
    rw [liftLinear_scalar]
    have ht := ((scalarMap D m).continuous.tendsto y).comp hy
    have hs := (L.continuous.tendsto x).comp hx
    have he : Tendsto (fun j => L (u j)) atTop (𝓝 (scalarMap D m y)) := by
      change Tendsto (fun j => scalarMap D m (liftLinear ho L h (u j))) atTop
        (𝓝 (scalarMap D m y)) at ht
      simpa only [liftLinear_scalar] using ht
    exact tendsto_nhds_unique he hs)

theorem liftL_scalar (ho : IsOpen D) (L : X →L[ℝ] WeakPartial.Scalar D)
    (h : ∀ x, ∃ u : graph D m, scalarMap D m u = L x) (x : X) :
    scalarMap D m (liftL ho L h x) = L x := liftLinear_scalar ho L h x

theorem exists_bounded_lift (ho : IsOpen D) (L : X →L[ℝ] WeakPartial.Scalar D)
    (h : ∀ x, RawOrder D m (L x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ u : graph D m,
      scalarMap D m u = L x ∧ ‖u‖ ≤ C * ‖x‖ := by
  have he (x : X) : ∃ u : graph D m, scalarMap D m u = L x := by
    obtain ⟨u, hu⟩ := h x
    exact ⟨u, Lp.ext hu⟩
  exact ⟨‖liftL ho L he‖, norm_nonneg (liftL ho L he), fun x =>
    ⟨liftL ho L he x, liftL_scalar ho L he x, (liftL ho L he).le_opNorm x⟩⟩

end HotSpots.WeakArray
