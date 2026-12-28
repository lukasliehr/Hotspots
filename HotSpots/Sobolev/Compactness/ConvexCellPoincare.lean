import HotSpots.Sobolev.Compactness.ConvexSegmentAveraging
import HotSpots.Sobolev.Compactness.FiniteMean

/-! An explicit Poincaré estimate for the actual weak gradient on bounded convex cells. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

theorem smooth_double_difference_bound [IsFiniteMeasure (volume.restrict K)]
    (hK : MeasurableSet K) (hc : Convex ℝ K)
    {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f)
    {L : ℝ} (hL : 0 ≤ L) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ L) :
    (∫ y in K, ∫ x in K, (f x - f y) ^ 2) ≤
      L ^ 2 * ((2 : ℝ) ^ d * volume.real K * ∫ x in K, ‖gradient f x‖ ^ 2) := by
  let μ := volume.restrict K
  have hf2 : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hcf
  have hd : Integrable (fun p : Space d × Space d => (f p.2 - f p.1) ^ 2) (μ.prod μ) :=
    ((hf2.comp_snd μ).sub (hf2.comp_fst μ)).integrable_sq
  have hG := continuous_gradient hf
  have hcG := compactSupport_gradient hcf
  have htri := segment_triple_integrable (K := K) hG hcG
  calc
    _ = ∫ p : Space d × Space d, (f p.2 - f p.1) ^ 2 ∂(μ.prod μ) :=
      (integral_prod _ hd).symm
    _ ≤ L ^ 2 * ∫ p : Space d × Space d, (∫ s in Icc (0 : ℝ) 1,
          ‖gradient f (homothety p.1 s p.2)‖ ^ 2) ∂(μ.prod μ) := by
      rw [← integral_const_mul]
      apply integral_mono_ae hd (htri.integral_prod_left.const_mul _)
      have hx : ∀ᵐ p : Space d × Space d ∂(μ.prod μ), p.1 ∈ K :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK)
      have hy : ∀ᵐ p : Space d × Space d ∂(μ.prod μ), p.2 ∈ K :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK)
      filter_upwards [hx, hy] with p hx hy
      simpa only [Real.norm_eq_abs, sq_abs] using
        segment_energy_bound_of_dist_le hf p.2 p.1 hL (hdiam p.2 hy p.1 hx)
    _ ≤ _ := mul_le_mul_of_nonneg_left (segment_triple_integral_bound hK hc hG hcG) (sq_nonneg _)

theorem smooth_cell_poincare [IsFiniteMeasure (volume.restrict K)]
    (hK : MeasurableSet K) (hc : Convex ℝ K) (hm : 0 < volume.real K)
    {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f)
    {L : ℝ} (hL : 0 ≤ L) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ L) :
    (∫ x in K, (f x - FiniteMean.mean (volume.restrict K) f) ^ 2) ≤
      ((2 : ℝ) ^ d / 2) * L ^ 2 * ∫ x in K, ‖gradient f x‖ ^ 2 := by
  have hf2 : MemLp f 2 (volume.restrict K) := hf.continuous.memLp_of_hasCompactSupport hcf
  have hm' : (volume.restrict K).real univ = volume.real K := by simp [Measure.real]
  rw [FiniteMean.variance_identity _ hf2 (by rw [hm']; exact hm.ne'), hm']
  calc
    _ ≤ (2 * volume.real K)⁻¹ *
        (L ^ 2 * ((2 : ℝ) ^ d * volume.real K * ∫ x in K, ‖gradient f x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (smooth_double_difference_bound hK hc hf hcf hL hdiam) (by positivity)
    _ = _ := by field_simp

theorem cell_volume_pos (ho : IsOpen K) (hb : Bornology.IsBounded K) (hn : K.Nonempty) :
    0 < volume.real K := ENNReal.toReal_pos (ho.measure_pos volume hn).ne'
      (hb.measure_lt_top (μ := volume)).ne

theorem cell_poincare (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    {L : ℝ} (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ L) :
    (∫ x in K, (f x - FiniteMean.mean (volume.restrict K) f) ^ 2) ≤
      ((2 : ℝ) ^ d / 2) * L ^ 2 * ∫ x in K, ‖G x‖ ^ 2 := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hm := cell_volume_pos ho hb hn
  have hL : 0 ≤ L := by
    obtain ⟨x, hx⟩ := hn
    simpa only [dist_self] using hdiam x hx x hx
  obtain ⟨u, hu, hs, ht⟩ := Sobolev.exists_smooth_graph_approximation ho hb hc hn hf
  have hscalar : Tendsto (fun n => (hu n).1.toLp (u n)) atTop (𝓝 (hf.1.toLp f)) :=
    ((Sobolev.scalarMap K).continuous.tendsto (Sobolev.ofHasH1Gradient hf)).comp ht
  have hgradient : Tendsto (fun n => (hu n).2.1.toLp (gradient (u n))) atTop (𝓝 (hf.2.1.toLp G)) :=
    ((Sobolev.gradientMap K).continuous.tendsto (Sobolev.ofHasH1Gradient hf)).comp ht
  have hcenter : Tendsto
      (fun n => FiniteMean.center (volume.restrict K) ((hu n).1.toLp (u n))) atTop
      (𝓝 (FiniteMean.center (volume.restrict K) (hf.1.toLp f))) :=
    ((FiniteMean.center (volume.restrict K)).continuous.tendsto (hf.1.toLp f)).comp hscalar
  have hleft : Tendsto
      (fun n => ∫ x in K, (u n x - FiniteMean.mean (volume.restrict K) (u n)) ^ 2) atTop
      (𝓝 (∫ x in K, (f x - FiniteMean.mean (volume.restrict K) f) ^ 2)) := by
    simpa only [FiniteMean.norm_center_toLp_sq] using hcenter.norm.pow 2
  have hright : Tendsto (fun n => ∫ x in K, ‖gradient (u n) x‖ ^ 2) atTop
      (𝓝 (∫ x in K, ‖G x‖ ^ 2)) := by
    simpa only [norm_toLp_sq] using hgradient.norm.pow 2
  exact le_of_tendsto_of_tendsto hleft (hright.const_mul (((2 : ℝ) ^ d / 2) * L ^ 2))
    (Eventually.of_forall fun n => smooth_cell_poincare ho.measurableSet hc hm
      ((hs n).1.of_le (by simp)) (hs n).2 hL hdiam)

end HotSpots.ConvexDomain
