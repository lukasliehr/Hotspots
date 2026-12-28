import HotSpots.Sobolev.Cylinder.IntervalEndpointFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact entrance and mass estimates for a nonincreasing interval weight. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.RealLine

theorem continuous_weight_square_integrable {a b : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x => w x * g x ^ 2) (Ioo a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact hg.integrable_sq.bdd_mul ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hM x (Ioo_subset_Icc_self hx))

theorem ac_entrance_increment_sq {A : ℝ} (hA : 0 ≤ A) {F g : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 A) (hg : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g) :
    (F A - F 0) ^ 2 ≤ A * ∫ x in Ioo 0 A, g x ^ 2 := by
  have h := ac_pointwise_le hA hF hg hd ⟨hA, le_rfl⟩ ⟨le_rfl, hA⟩
  simp only [sub_zero, abs_of_nonneg hA] at h
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr h
  rw [mul_pow, Real.sq_sqrt hA, Sobolev.norm_toLp_sq hg] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

theorem monotone_weight_increment {A x : ℝ} (hA : 0 ≤ A) (hx : x ∈ Icc 0 A)
    {F g w : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 ≤ w t)
    (hm : AntitoneOn w (Icc 0 A)) :
    w x * (F x - F 0) ^ 2 ≤ x * ∫ t in Ioo 0 A, w t * g t ^ 2 := by
  have hsub : Ioo 0 x ⊆ Ioo 0 A := Ioo_subset_Ioo le_rfl hx.2
  have hsubcc : uIcc 0 x ⊆ uIcc 0 A := by
    rw [uIcc_of_le hx.1, uIcc_of_le hA]
    exact Icc_subset_Icc le_rfl hx.2
  have hg' := hg.mono_measure (Measure.restrict_mono_set volume hsub)
  have hd' := ae_restrict_of_ae_restrict_of_subset hsub hd
  have hinc := ac_entrance_increment_sq hx.1 (hF.mono hsubcc) hg' hd'
  have hi := continuous_weight_square_integrable hw hg
  have hwinc : w x * (∫ t in Ioo 0 x, g t ^ 2) ≤ ∫ t in Ioo 0 x, w t * g t ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hg'.integrable_sq.const_mul (w x)) (hi.mono_set hsub) measurableSet_Ioo
    intro t ht
    exact mul_le_mul_of_nonneg_right (hm ⟨ht.1.le, ht.2.le.trans hx.2⟩ hx ht.2.le) (sq_nonneg _)
  have hE : (∫ t in Ioo 0 x, w t * g t ^ 2) ≤ ∫ t in Ioo 0 A, w t * g t ^ 2 := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (hp t (Ioo_subset_Icc_self ht)) (sq_nonneg _)
    · exact Eventually.of_forall fun t ht => hsub ht
  calc
    _ ≤ w x * (x * ∫ t in Ioo 0 x, g t ^ 2) := mul_le_mul_of_nonneg_left hinc (hp x hx)
    _ = x * (w x * ∫ t in Ioo 0 x, g t ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hwinc.trans hE) hx.1

theorem monotone_weight_pointwise {A x : ℝ} (hA : 0 ≤ A) (hx : x ∈ Icc 0 A)
    {F g w : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 ≤ w t)
    (hm : AntitoneOn w (Icc 0 A)) :
    w x * F x ^ 2 ≤ 2 * w 0 * F 0 ^ 2 + 2 * x * ∫ t in Ioo 0 A, w t * g t ^ 2 := by
  have hinc := monotone_weight_increment hA hx hF hg hd hw hp hm
  have hsq : F x ^ 2 ≤ 2 * F 0 ^ 2 + 2 * (F x - F 0) ^ 2 := by
    nlinarith [sq_nonneg (F x - 2 * F 0)]
  have hweight := mul_le_mul_of_nonneg_right (hm ⟨le_rfl, hA⟩ hx hx.1) (sq_nonneg (F 0))
  have h := mul_le_mul_of_nonneg_left hsq (hp x hx)
  nlinarith

theorem monotone_weight_mass {A : ℝ} (hA : 0 ≤ A)
    {F g w : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 ≤ w t)
    (hm : AntitoneOn w (Icc 0 A)) :
    (∫ x in Ioo 0 A, w x * F x ^ 2) ≤
      2 * A * w 0 * F 0 ^ 2 + A ^ 2 * ∫ t in Ioo 0 A, w t * g t ^ 2 := by
  let E := ∫ t in Ioo 0 A, w t * g t ^ 2
  have hFc : ContinuousOn F (Icc 0 A) := by simpa only [uIcc_of_le hA] using hF.continuousOn
  have hleft := continuous_weight_square_integrable hw (continuous_memLp_interval hFc)
  have hright : IntegrableOn (fun x : ℝ => 2 * w 0 * F 0 ^ 2 + (2 * E) * x) (Ioo 0 A) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have h := setIntegral_mono_on hleft hright measurableSet_Ioo (fun x hx => by
    have hi := monotone_weight_pointwise hA (Ioo_subset_Icc_self hx) hF hg hd hw hp hm
    dsimp [E]
    nlinarith)
  have hid : (∫ x in Ioo 0 A, x) = A ^ 2 / 2 := by
    rw [← intervalIntegral_eq_setIntegral hA, integral_id]
    ring
  have hconst : (∫ _x in Ioo 0 A, 2 * w 0 * F 0 ^ 2) = A * (2 * w 0 * F 0 ^ 2) := by
    rw [integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hA, smul_eq_mul]
  have hidInt : IntegrableOn (fun x : ℝ => x) (Ioo 0 A) :=
    (continuousOn_id.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_add (integrable_const _) (hidInt.const_mul (2 * E)), hconst, integral_const_mul, hid] at h
  dsimp [E] at h
  nlinarith

end HotSpots.RealLine
