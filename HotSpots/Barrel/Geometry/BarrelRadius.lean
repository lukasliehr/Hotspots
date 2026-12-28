import HotSpots.Barrel.Geometry.BarrelWeights

/-! Exact radial scale and its Lipschitz constant. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped NNReal

namespace HotSpots.Barrel

def radius {α : Type*} (p : ℕ) (T : ℝ) (V : α → ℝ) (x : α) : ℝ :=
  Real.sqrt (2 * T * p) * (1 - V x / p)

theorem radius_scale_quotient {p : ℕ} (hp : 0 < p) {T : ℝ} (hT : 0 ≤ T) :
    Real.sqrt (2 * T * p) / p = Real.sqrt (2 * T / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp'
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * T), Real.sqrt_div (by positivity : 0 ≤ 2 * T)]
  apply (div_eq_div_iff hp'.ne' hs.ne').mpr
  rw [mul_assoc, ← pow_two, Real.sq_sqrt hp'.le]

theorem radius_pos {α : Type*} {p : ℕ} (hp : 0 < p) {T : ℝ} (hT : 0 < T)
    {V : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hMp : 2 * M < (p : ℝ))
    {x : α} (hx : V x ≤ M) : 0 < radius p T V x := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply mul_pos (Real.sqrt_pos.mpr (by positivity))
  have h := (div_lt_one hp').mpr (show V x < (p : ℝ) by linarith)
  linarith

theorem radius_continuousOn {X : Type*} [TopologicalSpace X] (p : ℕ) (T : ℝ)
    {V : X → ℝ} {S : Set X} (hV : ContinuousOn V S) : ContinuousOn (radius p T V) S :=
  continuousOn_const.mul (continuousOn_const.sub (hV.div_const _))

theorem radius_lipschitzOn {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {V : X → ℝ} {L : ℝ≥0} (hV : LipschitzOnWith L V S)
    {p : ℕ} (hp : 0 < p) {T : ℝ} (hT : 0 ≤ T) :
    LipschitzOnWith (⟨Real.sqrt (2 * T / p), Real.sqrt_nonneg _⟩ * L) (radius p T V) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have he : radius p T V x - radius p T V y =
      (Real.sqrt (2 * T * p) / p) * (V y - V x) := by dsimp [radius]; ring
  rw [Real.dist_eq, he, radius_scale_quotient hp hT, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm (V y) (V x)]
  have h := mul_le_mul_of_nonneg_left (hV.dist_le_mul x hx y hy) (Real.sqrt_nonneg (2 * T / p))
  change Real.sqrt (2 * T / p) * |V x - V y| ≤
    (Real.sqrt (2 * T / p) * (L : ℝ)) * dist x y
  simpa only [Real.dist_eq, mul_assoc] using h

end HotSpots.Barrel
