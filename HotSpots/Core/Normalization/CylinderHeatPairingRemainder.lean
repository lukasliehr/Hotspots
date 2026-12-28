import HotSpots.Core.Normalization.CylinderHeatEigenRescaled
import HotSpots.Core.Normalization.L2PositivePairing

/-! A ground-profile lower bound and a Duhamel bound control the averaged stationary remainder. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev

private theorem pairing_remainder_algebra {c P U TP TU TG la lb t E D : ℝ}
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hgap : 0 ≤ (la - lb) * t)
    (hinit : c * TP - TG ≤ TU) (hprofile : Real.exp (lb * t) * TP = P)
    (hD : Real.exp (la * t) * TU - U ≤ D) (hE : Real.exp (la * t) * TG ≤ E) :
    c * P - U ≤ E + D := by
  have he : Real.exp (la * t) = Real.exp ((la - lb) * t) * Real.exp (lb * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ := mul_le_mul_of_nonneg_left hinit (Real.exp_pos (la * t)).le
  have h₂ := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hgap) (mul_nonneg hc hP)
  have hterm : Real.exp (la * t) * (c * TP) = Real.exp ((la - lb) * t) * (c * P) := by
    rw [he, ← hprofile]
    ring
  nlinarith only [h₁, h₂, hterm, hD, hE]

theorem heat_pairing_remainder_le {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (W : Weight (domain A B)) (base ev c : ℝ) (hc0 : 0 ≤ c)
    (φ : mixedSpace hA ho hb hc hn W) (ρ U g : ScalarL2 W)
    (hφ : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W φ.val v.val = base * inner ℝ (scalarMap W φ.val) (scalarMap W v.val))
    (hρ : ∀ᵐ z ∂W.measure, 0 ≤ ρ z) (hφ0 : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W φ.val z)
    (hinit : ∀ᵐ z ∂W.measure, c * scalarMap W φ.val z - g z ≤ U z)
    {t E D : ℝ} (ht : 0 ≤ t) (hgap : 0 ≤ (ev - base) * t)
    (hD : inner ℝ ρ (Real.exp (ev * t) • mixedHeat hA ho hb hc hn W t.toNNReal U - U) ≤ D)
    (hE : inner ℝ ρ (Real.exp (ev * t) • mixedHeat hA ho hb hc hn W t.toNNReal g) ≤ E) :
    inner ℝ ρ (c • scalarMap W φ.val - U) ≤ E + D := by
  let T := mixedHeat hA ho hb hc hn W t.toNNReal
  let P := scalarMap W φ.val
  have hini : ∀ᵐ z ∂W.measure, (c • P - g) z ≤ U z := by
    filter_upwards [hinit, Lp.coeFn_sub (c • P) g, Lp.coeFn_smul c P] with z hz ha hs
    rw [ha, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul]
    exact hz
  have hh := OrderL2.inner_mono_ae ρ (T (c • P - g)) (T U) hρ
    (mixedHeat_order hA ho hb hc hn W t.toNNReal (c • P - g) U hini)
  rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at hh
  have he := mixedHeat_weak_eigen_rescaled hA ho hb hc hn W base φ hφ ht
  have hpe := congrArg (fun f => inner ℝ ρ f) he
  rw [real_inner_smul_right] at hpe
  rw [inner_sub_right, real_inner_smul_right] at hD ⊢
  rw [real_inner_smul_right] at hE
  exact pairing_remainder_algebra hc0 (OrderL2.inner_nonneg ρ P hρ hφ0) hgap hh hpe hD hE

end HotSpots.Cylinder
