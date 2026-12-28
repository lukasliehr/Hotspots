import HotSpots.Barrel.RadialSpectrum.BarrelRadialRestriction
import HotSpots.Sobolev.Cylinder.IntervalEndpointFormula
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth one-dimensional radial Green identity, retaining the actual
outer endpoint and discharging the zero-radius term from B'(0)=0. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Barrel

def radialFlux (p : ℕ) (R : ℝ) (B : ℝ → ℝ) (s : ℝ) : ℝ :=
  (p : ℝ) / R * (s ^ (p - 1) * deriv B (R * s))

def radialLaplacianValue (p : ℕ) (B : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv B) r + ((p : ℝ) - 1) / r * deriv B r

theorem radialFlux_contDiff {p : ℕ} {R : ℝ} {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) :
    ContDiff ℝ 1 (radialFlux p R B) := by
  have hd : ContDiff ℝ 1 (deriv B) := hB.deriv'
  exact contDiff_const.mul ((contDiff_id.pow (p - 1)).mul
    (hd.comp (contDiff_const.mul contDiff_id)))

theorem radialFlux_deriv {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 < R)
    {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) {s : ℝ} (hs : 0 < s) :
    deriv (radialFlux p R B) s =
      (p : ℝ) * s ^ (p - 1) * radialLaplacianValue p B (R * s) := by
  have hD := (hB.differentiable_deriv_two (R * s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_mul R)
  have h := (((hasDerivAt_id s).pow (p - 1)).mul hD).const_mul ((p : ℝ) / R)
  change HasDerivAt (radialFlux p R B)
    ((p : ℝ) / R * (((p - 1 : ℕ) : ℝ) * s ^ (p - 1 - 1) * 1 * deriv B (R * s) +
      s ^ (p - 1) * (deriv (deriv B) (R * s) * (R * 1)))) s at h
  rw [h.deriv, radialLaplacianValue]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  cases n with
  | zero => simp; field_simp [hR.ne']
  | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.cast_succ, mul_one]
      rw [pow_succ]
      field_simp [hR.ne', hs.ne']
      ring

theorem radialFlux_zero {p : ℕ} {R : ℝ} {B : ℝ → ℝ} (hB0 : deriv B 0 = 0) :
    radialFlux p R B 0 = 0 := by simp [radialFlux, hB0]

theorem radialFlux_one (p : ℕ) (R : ℝ) (B : ℝ → ℝ) :
    radialFlux p R B 1 = (p : ℝ) * deriv B R / R := by
  simp [radialFlux, div_mul_eq_mul_div]

theorem smooth_radial_green {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 < R)
    {B H : ℝ → ℝ} (hB : ContDiff ℝ 2 B) (hB0 : deriv B 0 = 0)
    (hH : ContDiff ℝ 1 H) :
    (∫ s, (deriv B (R * s) / R) * deriv H s ∂beta p) =
      ((p : ℝ) * deriv B R / R) * H 1 -
        ∫ s, radialLaplacianValue p B (R * s) * H s ∂beta p := by
  have h := RealLine.ac_green (by norm_num : (0 : ℝ) ≤ 1)
    hH.contDiffOn.absolutelyContinuousOnInterval EventuallyEq.rfl EventuallyEq.rfl
    (radialFlux_contDiff (p := p) (R := R) hB).contDiffOn.absolutelyContinuousOnInterval
  have hl : (∫ s in Ioo (0 : ℝ) 1, deriv H s * radialFlux p R B s) =
      ∫ s, (deriv B (R * s) / R) * deriv H s ∂beta p := by
    rw [beta_integral hp]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by dsimp [radialFlux]; ring
  have hr : (∫ s in Ioo (0 : ℝ) 1, H s * deriv (radialFlux p R B) s) =
      ∫ s, radialLaplacianValue p B (R * s) * H s ∂beta p := by
    rw [beta_integral hp]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [radialFlux_deriv hp hR hB hs.1]
    ring
  rw [hl, hr, radialFlux_zero hB0, radialFlux_one, mul_zero, sub_zero] at h
  simpa only [mul_comm] using h

end HotSpots.Barrel
