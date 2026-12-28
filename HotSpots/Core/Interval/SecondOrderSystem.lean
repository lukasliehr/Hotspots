import HotSpots.Core.Interval.IntervalODEStability
import HotSpots.Core.Interval.ConstantDriftClassical

/-! The first-order real system for F'' = b F' - mu F, with explicit
operator-norm bounds for its coefficients and their differences. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.IntervalODE

def secondOrderSystem (b μ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-μ) • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem secondOrderSystem_apply (b μ : ℝ) (z : ℝ × ℝ) :
    secondOrderSystem b μ z = (z.2, b * z.2 - μ * z.1) := by
  change (z.2, -μ * z.1 + b * z.2) = (z.2, b * z.2 - μ * z.1)
  congr 1
  ring

theorem secondOrderSystem_norm (b μ : ℝ) : ‖secondOrderSystem b μ‖ ≤ 1 + |μ| + |b| := by
  unfold secondOrderSystem
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  apply max_le
  · have h := ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    linarith [abs_nonneg μ, abs_nonneg b]
  · have h := norm_add_le ((-μ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (b • ContinuousLinearMap.snd ℝ ℝ ℝ)
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, ContinuousLinearMap.norm_fst,
      ContinuousLinearMap.norm_snd, mul_one] at h
    linarith

theorem secondOrderSystem_sub_norm (b μ d ν : ℝ) :
    ‖secondOrderSystem b μ - secondOrderSystem d ν‖ ≤ |μ - ν| + |b - d| := by
  have he : secondOrderSystem b μ - secondOrderSystem d ν =
      (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
        ((ν - μ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b - d) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [sub_apply, secondOrderSystem_apply, secondOrderSystem_apply]
    change (z.2 - z.2, (b * z.2 - μ * z.1) - (d * z.2 - ν * z.1)) =
      (0, (ν - μ) * z.1 + (b - d) * z.2)
    apply Prod.ext <;> dsimp <;> ring
  rw [he, ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have h := norm_add_le ((ν - μ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
    ((b - d) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  simpa only [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_fst,
    ContinuousLinearMap.norm_snd, mul_one, abs_sub_comm ν μ] using h

def derivativeState (A : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (F t, derivWithin F (Icc 0 A) t)

theorem derivativeState_continuous {A : ℝ} (hA : 0 < A) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 A)) : ContinuousOn (derivativeState A F) (Icc 0 A) :=
  hF.continuousOn.prodMk
    (hF.derivWithin (uniqueDiffOn_Icc hA) (by norm_num) :
      ContDiffOn ℝ 1 (derivWithin F (Icc 0 A)) (Icc 0 A)).continuousOn

theorem derivativeState_hasDerivWithinAt {A μ : ℝ} (hA : 0 < A) {F b : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (heq : ∀ t ∈ Icc 0 A, -derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t +
      b t * derivWithin F (Icc 0 A) t = μ * F t) :
    ∀ t ∈ Icc 0 A, HasDerivWithinAt (derivativeState A F)
      (secondOrderSystem (b t) μ (derivativeState A F t)) (Icc 0 A) t := by
  have hG : ContDiffOn ℝ 1 (derivWithin F (Icc 0 A)) (Icc 0 A) :=
    hF.derivWithin (uniqueDiffOn_Icc hA) (by norm_num)
  intro t ht
  have hd := (((hF.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).prodMk
    (((hG.differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
  rw [secondOrderSystem_apply]
  change HasDerivWithinAt (fun s => (F s, derivWithin F (Icc 0 A) s))
    (derivWithin F (Icc 0 A) t, b t * derivWithin F (Icc 0 A) t - μ * F t) (Icc 0 A) t
  have he : b t * derivWithin F (Icc 0 A) t - μ * F t =
      derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t := by linarith [heq t ht]
  rw [he]
  exact hd

end HotSpots.IntervalODE
