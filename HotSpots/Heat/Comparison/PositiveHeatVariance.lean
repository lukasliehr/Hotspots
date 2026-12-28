import HotSpots.Heat.Continuity.NeumannContinuousHeat

/-! Pointwise variance identities for positive, constant-preserving heat.
The statements apply to the actual continuous Neumann semigroup, including
time zero and every point of the closed domain. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.PositiveHeat

variable {X : Type*} [TopologicalSpace X]

theorem centered_square (f : C(X, ℝ)) (a : ℝ) :
    (f - ContinuousMap.const X a) ^ 2 =
      f ^ 2 - (2 * a) • f + ContinuousMap.const X (a ^ 2) := by
  ext x
  simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem variance_center (T : C(X, ℝ) →ₗ[ℝ] C(X, ℝ))
    (hconst : ∀ a, T (ContinuousMap.const X a) = ContinuousMap.const X a)
    (f : C(X, ℝ)) (x : X) (a : ℝ) :
    T (f ^ 2) x - (T f x) ^ 2 =
      T ((f - ContinuousMap.const X a) ^ 2) x - (T f x - a) ^ 2 := by
  rw [centered_square, map_add, map_sub, map_smul, hconst]
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
  ring

theorem variance_nonneg (T : C(X, ℝ) →ₗ[ℝ] C(X, ℝ))
    (hconst : ∀ a, T (ContinuousMap.const X a) = ContinuousMap.const X a)
    (hpos : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T f x)
    (f : C(X, ℝ)) (x : X) : 0 ≤ T (f ^ 2) x - (T f x) ^ 2 := by
  rw [variance_center T hconst f x (T f x), sub_self, zero_pow (by norm_num), sub_zero]
  exact hpos _ (fun y => sq_nonneg _) x

theorem variance_le_center (T : C(X, ℝ) →ₗ[ℝ] C(X, ℝ))
    (hconst : ∀ a, T (ContinuousMap.const X a) = ContinuousMap.const X a)
    (f : C(X, ℝ)) (x : X) (a : ℝ) :
    T (f ^ 2) x - (T f x) ^ 2 ≤ T ((f - ContinuousMap.const X a) ^ 2) x := by
  rw [variance_center T hconst f x a]
  exact sub_le_self _ (sq_nonneg _)

end HotSpots.PositiveHeat

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]

theorem continuousNeumannHeat_variance_nonneg (t : ℝ≥0) (f : C(closure D, ℝ))
    (x : closure D) :
    0 ≤ continuousNeumannHeat W hd ho hb hc hn hL hUc hw t (f ^ 2) x -
      (continuousNeumannHeat W hd ho hb hc hn hL hUc hw t f x) ^ 2 := by
  refine PositiveHeat.variance_nonneg
    (continuousNeumannHeat W hd ho hb hc hn hL hUc hw t).toLinearMap
    (continuousNeumannHeat_const W hd ho hb hc hn hL hUc hw t) ?_ f x
  intro g hg y
  change 0 ≤ continuousNeumannHeat W hd ho hb hc hn hL hUc hw t g y
  have h := continuousNeumannHeat_order W hd ho hb hc hn hL hUc hw t 0 g hg y
  simpa only [map_zero, ContinuousMap.zero_apply] using h

theorem continuousNeumannHeat_variance_le_center (t : ℝ≥0) (f : C(closure D, ℝ))
    (x : closure D) (a : ℝ) :
    continuousNeumannHeat W hd ho hb hc hn hL hUc hw t (f ^ 2) x -
      (continuousNeumannHeat W hd ho hb hc hn hL hUc hw t f x) ^ 2 ≤
        continuousNeumannHeat W hd ho hb hc hn hL hUc hw t
          ((f - ContinuousMap.const (closure D) a) ^ 2) x :=
  PositiveHeat.variance_le_center
    (continuousNeumannHeat W hd ho hb hc hn hL hUc hw t).toLinearMap
    (continuousNeumannHeat_const W hd ho hb hc hn hL hUc hw t) f x a

end HotSpots.WeightedSobolev
