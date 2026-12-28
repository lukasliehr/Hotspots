import HotSpots.Barrel.Geometry.BarrelRadius
import HotSpots.Barrel.Angular.BarrelGraphDensity

/-! The actual polynomial barrel radius supplies the convexity, positivity
and upper radius hypotheses used in angular exclusion. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Barrel

theorem radius_le_scale {α : Type*} (p : ℕ) (T : ℝ) {V : α → ℝ} {x : α} (hx : 0 ≤ V x) :
    radius p T V x ≤ Real.sqrt (2 * T * p) := by
  have hd : 0 ≤ V x / (p : ℝ) := div_nonneg hx (Nat.cast_nonneg p)
  have hs := Real.sqrt_nonneg (2 * T * p)
  unfold radius
  nlinarith

theorem radius_concave {k : ℕ} {S : Set (Space k)} {V : Space k → ℝ}
    (hV : ConvexOn ℝ S V) (p : ℕ) (T : ℝ) : ConcaveOn ℝ S (radius p T V) := by
  have hc : 0 ≤ Real.sqrt (2 * T * p) / (p : ℝ) := by positivity
  have h := (ConcaveOn.smul hc hV.neg).add_const (Real.sqrt (2 * T * p))
  convert h using 1 <;> first | rfl | (funext x; dsimp [radius]; ring)

theorem radius_smoothGraphDensity {k p : ℕ} {D : Set (Space k)} (W : BaseWeight D)
    (hD : IsBoundedConvexDomain D) {V : Space k → ℝ} (hV : ContinuousOn V (closure D))
    (hconv : ConvexOn ℝ (closure D) V) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ closure D, V x ≤ M) (hp : 0 < p) (hMp : 2 * M < (p : ℝ))
    {T : ℝ} (hT : 0 < T) :
    WeightedSobolev.SmoothGraphDensity (W.onBarrel p hD.2.1 (radius_continuousOn p T hV)) :=
  barrel_smoothGraphDensity W hD.2.1 (radius_continuousOn p T hV) hD (radius_concave hconv p T)
    (fun x hx => radius_pos hp hT hM hMp (hbound x hx))

end HotSpots.Barrel
