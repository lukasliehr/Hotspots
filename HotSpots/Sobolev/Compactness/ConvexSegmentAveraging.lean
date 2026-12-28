import HotSpots.Sobolev.Compactness.SegmentEnergy

/-! Uniform control of segment averaging by nonsingular changes of variables. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.ConvexDomain

variable {d : ℕ}

theorem jacobian_le_two_pow {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : jacobian d t ≤ (2 : ℝ) ^ d := by
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
  rw [jacobian, abs_of_pos (inv_pos.mpr (pow_pos hp _))]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ d)⁻¹ :=
      inv_anti₀ (pow_pos (by norm_num) _) (pow_le_pow_left₀ (by norm_num) ht _)
    _ = _ := by rw [← inv_pow]; norm_num

theorem homothety_reverse (x y : Space d) (s : ℝ) :
    homothety y s x = homothety x (1 - s) y := by
  unfold homothety
  module

theorem compact_comp_memLp {α E : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {G : Space d → E} (hG : Continuous G) (hcG : HasCompactSupport G)
    {q : α → Space d} (hq : Continuous q) : MemLp (G ∘ q) 2 μ := by
  obtain ⟨C, hC⟩ := hcG.exists_bound_of_continuous hG
  exact MemLp.of_bound (hG.comp hq).aestronglyMeasurable C (Eventually.of_forall fun x => hC (q x))

variable {K : Set (Space d)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem segment_product_integrable [IsFiniteMeasure (volume.restrict K)]
    {G : Space d → E} (hG : Continuous G) (hcG : HasCompactSupport G) (s : ℝ) :
    Integrable (fun p : Space d × Space d => ‖G (homothety p.1 s p.2)‖ ^ 2)
      ((volume.restrict K).prod (volume.restrict K)) := by
  apply (compact_comp_memLp hG hcG ?_).norm.integrable_sq
  exact continuous_fst.add ((continuous_snd.sub continuous_fst).const_smul s)

theorem segment_average_large_parameter [IsFiniteMeasure (volume.restrict K)]
    (hK : MeasurableSet K) (hc : Convex ℝ K)
    {G : Space d → E} (hG : Continuous G) (hcG : HasCompactSupport G)
    {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) (hs1 : s ≤ 1) :
    (∫ y in K, ∫ x in K, ‖G (homothety y s x)‖ ^ 2) ≤
      (2 : ℝ) ^ d * volume.real K * ∫ x in K, ‖G x‖ ^ 2 := by
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hmem : MemLp G 2 (volume.restrict K) := hG.memLp_of_hasCompactSupport hcG
  calc
    _ ≤ ∫ _y in K, (2 : ℝ) ^ d * ∫ x in K, ‖G x‖ ^ 2 := by
      apply integral_mono_ae (segment_product_integrable hG hcG s).integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem hK] with y hy
      exact (integral_sq_homothety_le y hp.ne'
        (fun x hx => homothety_mem hc hy hx hp.le hs1) hmem).trans
        (mul_le_mul_of_nonneg_right (jacobian_le_two_pow hs) (integral_nonneg fun _ => sq_nonneg _))
    _ = _ := by simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]; ring

omit [InnerProductSpace ℝ E] in
theorem segment_average_reverse [IsFiniteMeasure (volume.restrict K)]
    {G : Space d → E} (hG : Continuous G) (hcG : HasCompactSupport G) (s : ℝ) :
    (∫ y in K, ∫ x in K, ‖G (homothety y s x)‖ ^ 2) =
      ∫ y in K, ∫ x in K, ‖G (homothety y (1 - s) x)‖ ^ 2 := by
  rw [integral_integral_swap (segment_product_integrable hG hcG s)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only
      rw [homothety_reverse]

theorem segment_average_bound [IsFiniteMeasure (volume.restrict K)]
    (hK : MeasurableSet K) (hc : Convex ℝ K)
    {G : Space d → E} (hG : Continuous G) (hcG : HasCompactSupport G)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ y in K, ∫ x in K, ‖G (homothety y s x)‖ ^ 2) ≤
      (2 : ℝ) ^ d * volume.real K * ∫ x in K, ‖G x‖ ^ 2 := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ s
  · exact segment_average_large_parameter hK hc hG hcG hhalf hs.2
  · rw [segment_average_reverse hG hcG s]
    exact segment_average_large_parameter hK hc hG hcG (by linarith) (by linarith [hs.1])

omit [InnerProductSpace ℝ E] in
theorem segment_triple_integrable [IsFiniteMeasure (volume.restrict K)]
    {G : Space d → E} (hG : Continuous G) (hcG : HasCompactSupport G) :
    Integrable (fun p : (Space d × Space d) × ℝ => ‖G (homothety p.1.1 p.2 p.1.2)‖ ^ 2)
      (((volume.restrict K).prod (volume.restrict K)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  apply (compact_comp_memLp hG hcG ?_).norm.integrable_sq
  exact continuous_fst.fst.add
    (continuous_snd.smul (continuous_fst.snd.sub continuous_fst.fst))

theorem segment_triple_integral_bound [IsFiniteMeasure (volume.restrict K)]
    (hK : MeasurableSet K) (hc : Convex ℝ K)
    {G : Space d → E} (hG : Continuous G) (hcG : HasCompactSupport G) :
    (∫ p : Space d × Space d, (∫ s in Icc (0 : ℝ) 1,
      ‖G (homothety p.1 s p.2)‖ ^ 2) ∂((volume.restrict K).prod (volume.restrict K))) ≤
      (2 : ℝ) ^ d * volume.real K * ∫ x in K, ‖G x‖ ^ 2 := by
  rw [integral_integral_swap (segment_triple_integrable hG hcG)]
  calc
    _ ≤ ∫ _s in Icc (0 : ℝ) 1, (2 : ℝ) ^ d * volume.real K * ∫ x in K, ‖G x‖ ^ 2 := by
      apply integral_mono_ae (segment_triple_integrable hG hcG).integral_prod_right (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [integral_prod _ (segment_product_integrable hG hcG s)]
      exact segment_average_bound hK hc hG hcG hs
    _ = _ := by simp [Measure.real]

end HotSpots.ConvexDomain
