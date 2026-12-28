import HotSpots.Barrel.OuterTrace.BarrelRayEndpoint
import HotSpots.Barrel.OuterTrace.BarrelAnchoredTraceBound

/-! The sharp beta endpoint estimate on unaveraged product ray data. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HotSpots.Barrel

theorem beta_radius_mul_memLp {p : ℕ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg : MemLp g 2 (beta p)) : MemLp (fun s => s * g s) 2 (beta p) := by
  apply hg.of_le_mul (c := (1 : ℝ)) (measurable_id.aestronglyMeasurable.mul hg.1)
  filter_upwards [beta_ae_unit hp] with s hs
  change ‖s * g s‖ ≤ 1 * ‖g s‖
  rw [norm_mul, Real.norm_eq_abs s, abs_of_pos hs.1, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le

theorem beta_radius_energy_le {p : ℕ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg : MemLp g 2 (beta p)) :
    (∫ s, s ^ 2 * g s ^ 2 ∂beta p) ≤ ∫ s, g s ^ 2 ∂beta p := by
  have hi : Integrable (fun s => s ^ 2 * g s ^ 2) (beta p) := by
    simpa only [mul_pow] using (beta_radius_mul_memLp hp hg).integrable_sq
  apply integral_mono_ae hi hg.integrable_sq
  filter_upwards [beta_ae_unit hp] with s hs
  have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

theorem rayEndpoint_sq_le {β : Type*} {p : ℕ} (hp : 0 < p)
    {f g : ℝ × β → ℝ} {y : β} {H : ℝ → ℝ}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1)
    (he : H =ᵐ[beta p] (fun s => f (s, y)))
    (hd : ∀ a ∈ Ioo (0 : ℝ) 1,
      deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y)))
    (hf : MemLp H 2 (beta p)) (hg : MemLp (fun s => g (s, y)) 2 (beta p)) :
    ‖rayEndpoint f g y‖ ^ 2 ≤
      2 * (∫ s, ‖f (s, y)‖ ^ 2 ∂beta p) +
      (8 / (p : ℝ) ^ 2) * ∫ s, ‖g (s, y)‖ ^ 2 ∂beta p := by
  letI : MeasurableSpace β := ⊥
  let : NeZero p := ⟨hp.ne'⟩
  have hb := (radial_anchored_trace_bound hp hac hd hf (beta_radius_mul_memLp hp hg)).2
  have hi : (∫ s, H s ^ 2 ∂beta p) = ∫ s, f (s, y) ^ 2 ∂beta p :=
    integral_congr_ae (he.mono fun s hs => congrArg (fun t : ℝ => t ^ 2) hs)
  rw [hi] at hb
  have hb' := hb.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (beta_radius_energy_le hp hg) (by positivity)))
  rw [rayEndpoint_eq hp hac he hd]
  simpa only [Real.norm_eq_abs, sq_abs] using hb'

variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
  {p : ℕ} [NeZero p] (hp : 0 < p)
  {f g : ℝ × β → ℝ}
  (hf : MemLp f 2 ((beta p).prod ν)) (hg : MemLp g 2 ((beta p).prod ν))
  (hsec : ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
    (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
    H =ᵐ[beta p] (fun s => f (s, y)) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1,
      deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y))) ∧
    MemLp H 2 (beta p) ∧ MemLp (fun s => g (s, y)) 2 (beta p))

include hp hsec in
theorem rayEndpoint_sq_le_ae :
    ∀ᵐ y ∂ν, ‖rayEndpoint f g y‖ ^ 2 ≤
      2 * (∫ s, ‖f (s, y)‖ ^ 2 ∂beta p) +
      (8 / (p : ℝ) ^ 2) * ∫ s, ‖g (s, y)‖ ^ 2 ∂beta p := by
  filter_upwards [hsec] with y hy
  obtain ⟨H, hac, he, hd, hH, hg⟩ := hy
  exact rayEndpoint_sq_le hp hac he hd hH hg

include hp hf hg hsec in
theorem rayEndpoint_memLp : MemLp (rayEndpoint f g) 2 ν := by
  have hm := rayEndpoint_aestronglyMeasurable ν hp hf hg
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hfs := L2Sections.integral_sq_left_integrable hf
  have hgs := L2Sections.integral_sq_left_integrable hg
  apply ((hfs.const_mul 2).add (hgs.const_mul (8 / (p : ℝ) ^ 2))).mono' (hm.norm.pow 2)
  filter_upwards [rayEndpoint_sq_le_ae ν hp hsec] with y hy
  change ‖‖rayEndpoint f g y‖ ^ 2‖ ≤ _
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

include hp hf hg hsec in
theorem integral_rayEndpoint_sq_le :
    (∫ y, ‖rayEndpoint f g y‖ ^ 2 ∂ν) ≤
      2 * (∫ z, ‖f z‖ ^ 2 ∂(beta p).prod ν) +
      (8 / (p : ℝ) ^ 2) * ∫ z, ‖g z‖ ^ 2 ∂(beta p).prod ν := by
  have hfs := L2Sections.integral_sq_left_integrable hf
  have hgs := L2Sections.integral_sq_left_integrable hg
  have hi := integral_mono_ae (rayEndpoint_memLp ν hp hf hg hsec).norm.integrable_sq
    ((hfs.const_mul 2).add (hgs.const_mul (8 / (p : ℝ) ^ 2)))
    (rayEndpoint_sq_le_ae ν hp hsec)
  dsimp only [Pi.add_apply] at hi
  rw [integral_add (hfs.const_mul 2) (hgs.const_mul (8 / (p : ℝ) ^ 2)),
    integral_const_mul, integral_const_mul,
    L2Sections.integral_sq_left_eq hf, L2Sections.integral_sq_left_eq hg] at hi
  exact hi

end HotSpots.Barrel
