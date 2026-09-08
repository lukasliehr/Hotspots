import HotSpots.Foundations.Basic

/-! Stability of attained signed maxima and quotients with positive limiting
denominator. The maximum used here is the original `HotSpots.maxOn`. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots

theorem compact_maximum_stability {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty)
    {f g : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {ε : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ ε) :
    |sSup (f '' S) - sSup (g '' S)| ≤ ε := by
  obtain ⟨xf, hxf, hmf⟩ := (hS.image_of_continuousOn hf).sSup_mem (hne.image f)
  obtain ⟨xg, hxg, hmg⟩ := (hS.image_of_continuousOn hg).sSup_mem (hne.image g)
  have hlf := ((hS.image_of_continuousOn hf).isLUB_sSup (hne.image f)).1
    (mem_image_of_mem f hxg)
  have hlg := ((hS.image_of_continuousOn hg).isLUB_sSup (hne.image g)).1
    (mem_image_of_mem g hxf)
  have h₁ := (abs_le.mp (hfg xf hxf)).2
  have h₂ := (abs_le.mp (hfg xg hxg)).1
  rw [← hmf] at hlf
  rw [← hmg] at hlg
  rw [← hmf, ← hmg]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem maxOn_stability {d : ℕ} {S : Set (Space d)}
    (hS : IsCompact S) (hne : S.Nonempty) {f g : Space d → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {ε : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ ε) :
    |maxOn S f - maxOn S g| ≤ ε :=
  compact_maximum_stability hS hne hf hg hfg

theorem quotient_error_of_half_le {a b A B : ℝ} (hB : 0 < B) (hb : B / 2 ≤ b) :
    |a / b - A / B| ≤ (2 / B) * |a - A| + (2 * |A| / B ^ 2) * |b - B| := by
  have hb0 : 0 < b := by linarith
  have hi : b⁻¹ ≤ 2 / B := by
    calc
      _ ≤ (B / 2)⁻¹ := (inv_le_inv₀ hb0 (by linarith)).mpr hb
      _ = _ := by field_simp
  have h₁ : |a - A| / b ≤ (2 / B) * |a - A| := by
    have h := mul_le_mul_of_nonneg_right hi (abs_nonneg (a - A))
    simpa only [div_eq_mul_inv, mul_comm] using h
  have h₂ : |A| * |b - B| / (b * B) ≤ (2 * |A| / B ^ 2) * |b - B| := by
    have h := mul_le_mul_of_nonneg_right hi
      (show 0 ≤ |A| * |b - B| / B by positivity)
    calc
      _ = b⁻¹ * (|A| * |b - B| / B) := by ring
      _ ≤ (2 / B) * (|A| * |b - B| / B) := h
      _ = _ := by ring
  calc
    |a / b - A / B| = |(a - A) / b + A * (B - b) / (b * B)| := by
      congr 1
      field_simp
      ring
    _ ≤ |(a - A) / b| + |A * (B - b) / (b * B)| := abs_add_le _ _
    _ = |a - A| / b + |A| * |b - B| / (b * B) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hb0, abs_of_pos (mul_pos hb0 hB), abs_sub_comm B b]
    _ ≤ _ := add_le_add h₁ h₂

theorem positive_denominator_quotient_limit {ι : Type*} {l : Filter ι}
    {a b : ι → ℝ} {A B : ℝ} (ha : Tendsto a l (𝓝 A))
    (hb : Tendsto b l (𝓝 B)) (hB : 0 < B) :
    (∀ᶠ i in l, 0 < b i) ∧ Tendsto (fun i => a i / b i) l (𝓝 (A / B)) ∧
      (∀ᶠ i in l, |a i / b i - A / B| ≤
        (2 / B) * |a i - A| + (2 * |A| / B ^ 2) * |b i - B|) := by
  have hhalf : ∀ᶠ i in l, B / 2 < b i := hb.eventually (eventually_gt_nhds (by linarith))
  refine ⟨hhalf.mono (fun i hi => by linarith), ha.div hb hB.ne', ?_⟩
  exact hhalf.mono fun i hi => quotient_error_of_half_le hB hi.le

end HotSpots
