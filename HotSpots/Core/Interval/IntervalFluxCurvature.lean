import HotSpots.Core.Interval.IntervalCurvatureEigenvalue
import HotSpots.Core.Interval.IntervalMixedLowerBound

/-! Apply the curvature identity to the actual C2 representative supplied
by the interval weak equation. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.RealLine.ClassicalFlux

theorem curvature_lower_bound {A μ ρ : ℝ} (hA : 0 < A) {w f g p p' : ℝ → ℝ}
    (c : ClassicalFlux A μ w f g)
    (hw : ContinuousOn w (Icc 0 A)) (hwp : ∀ x ∈ Icc 0 A, 0 < w x)
    (hp : ContinuousOn p (Icc 0 A)) (hp' : ContinuousOn p' (Icc 0 A))
    (hwd : ∀ x ∈ Icc 0 A, HasDerivWithinAt w (-p x * w x) (Icc 0 A) x)
    (hpd : ∀ x ∈ Icc 0 A, HasDerivWithinAt p (p' x) (Icc 0 A) x)
    (hρ : ∀ x ∈ Icc 0 A, ρ ≤ p' x)
    (h0 : c.flux 0 = 0) (hEnd : c.flux A = 0) (hμ : 0 < μ)
    (hne : ∃ x ∈ Icc 0 A, c.value x ≠ 0) : ρ ≤ μ := by
  let q : ℝ → ℝ := fun x => c.flux x / w x
  have hq : ContinuousOn q (Icc 0 A) :=
    c.flux_contDiff.continuousOn.div hw (fun x hx => (hwp x hx).ne')
  have hqd : ∀ x ∈ Icc 0 A, HasDerivWithinAt q (p x * q x - μ * c.value x) (Icc 0 A) x := by
    intro x hx
    convert! (c.flux_derivative x hx).div (hwd x hx) (hwp x hx).ne' using 1
    dsimp only [q]
    field_simp [(hwp x hx).ne']
    ring
  exact IntervalCurvature.classical_eigenvalue_lower_bound hA.le hw hp hp'
    c.value_contDiff.continuousOn hq hwd hpd c.value_derivative hqd
    (by dsimp only [q]; rw [h0, zero_div])
    (by dsimp only [q]; rw [hEnd, zero_div])
    (fun x hx => (hwp x hx).le) hρ hμ
    (Interval.continuous_weighted_square_pos hA hw hwp c.value_contDiff.continuousOn hne)

end HotSpots.RealLine.ClassicalFlux
