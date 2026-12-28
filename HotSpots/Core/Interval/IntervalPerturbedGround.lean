import HotSpots.Core.Interval.IntervalEigenvaluePerturbation
import HotSpots.Core.Interval.ConstantDriftClassical

/-! The actual normalized perturbed mixed ground and its closed-interval
second-order differential equation in ordinary coordinates. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.IntervalPerturbation

open HotSpots.Interval

def ground {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    NormalizedMixedSolution A (mixedValue hA a ε 0) (density a ε) :=
  normalizedMixedGround hA (density a ε)
    ((density_smooth a ε).of_le (by simp) : ContDiff ℝ 1 (density a ε)).contDiffOn
    (fun t _ => density_pos a ε t)

theorem density_hasDerivAt (a ε x : ℝ) :
    HasDerivAt (density a ε) (-(a + 2 * ε * x) * density a ε x) x := by
  have hl : HasDerivAt (fun t : ℝ => -a * t - ε * t ^ 2) (-a - ε * (2 * x)) x := by
    have ha : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-a)
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 x
    exact ha.sub (hp.const_mul ε)
  have h := hl.exp
  unfold density
  convert h using 1
  ring

theorem classical_equation_of_weighted {A μ : ℝ} (hA : 0 < A) (a ε : ℝ)
    (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (heq : ∀ t ∈ Icc 0 A, HasDerivWithinAt
      (fun s => density a ε s * derivWithin F (Icc 0 A) s)
      (-μ * (density a ε t * F t)) (Icc 0 A) t) :
    ∀ t ∈ Icc 0 A, -derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t +
      (a + 2 * ε * t) * derivWithin F (Icc 0 A) t = μ * F t := by
  have hG : ContDiffOn ℝ 1 (derivWithin F (Icc 0 A)) (Icc 0 A) :=
    hF.derivWithin (uniqueDiffOn_Icc hA) (by norm_num)
  intro t ht
  have hd := ((density_hasDerivAt a ε t).hasDerivWithinAt (s := Icc 0 A)).mul
    (((hG.differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
  have he := ((heq t ht).derivWithin ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt ht)).symm.trans
    (hd.derivWithin ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt ht))
  apply mul_left_cancel₀ (density_pos a ε t).ne'
  nlinarith [he]

theorem ground_equation {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    ∀ t ∈ Icc 0 A,
      -derivWithin (derivWithin (ground hA a ε).value (Icc 0 A)) (Icc 0 A) t +
        (a + 2 * ε * t) * derivWithin (ground hA a ε).value (Icc 0 A) t =
          mixedValue hA a ε 0 * (ground hA a ε).value t :=
  classical_equation_of_weighted hA a ε _ (ground hA a ε).smooth (ground hA a ε).equation

end HotSpots.IntervalPerturbation
