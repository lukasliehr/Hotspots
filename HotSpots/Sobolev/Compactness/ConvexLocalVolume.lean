import HotSpots.Sobolev.Approximation.ConvexInnerBuffer
import HotSpots.Sobolev.WeakGradient.WeightNormalization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Uniform local volume inside a bounded open convex domain, including at its boundary. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

theorem exists_inner_outer_balls (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hn : K.Nonempty) :
    ∃ a ∈ K, ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ ball a r ⊆ K ∧
      closure K ⊆ closedBall a R := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho a ha
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall a |>.mp hb.closure
  exact ⟨a, ha, r, max r R, hr, le_max_left _ _, hball,
    hR.trans (closedBall_subset_closedBall (le_max_right _ _))⟩

def localVolumeConstant (d : ℕ) (r R : ℝ) : ℝ :=
  volume.real (ball (0 : Space d) 1) * (r / (2 * (R + r))) ^ d

theorem unit_ball_volume_pos : 0 < volume.real (ball (0 : Space d) 1) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
    (isBounded_ball.measure_lt_top (μ := volume)).ne

theorem localVolumeConstant_pos {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    0 < localVolumeConstant d r R := by
  unfold localVolumeConstant
  have hs : 0 < R + r := by linarith
  exact mul_pos unit_ball_volume_pos (pow_pos (div_pos hr (by positivity)) _)

theorem real_volume_ball (x : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = volume.real (ball (0 : Space d) 1) * r ^ d := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  simp only [Space, finrank_euclideanSpace_fin, measureReal_def, mul_comm]

/-- An explicit ball lies inside each intersection with a ball about the closure. -/
theorem local_inner_ball (ho : IsOpen K) (hc : Convex ℝ K)
    {a x : Space d} {r R ρ : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hx : x ∈ closure K) (hρ : 0 < ρ) (hρs : ρ ≤ R + r) :
    ball (homothety a (1 - ρ / (2 * (R + r))) x) (ρ / (2 * (R + r)) * r) ⊆
      K ∩ ball x ρ := by
  let θ : ℝ := ρ / (2 * (R + r))
  have hs : 0 < R + r := by linarith
  have hθ : 0 < θ := div_pos hρ (by positivity)
  have hθh : θ ≤ 1 / 2 := by
    dsimp [θ]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (R + r))).mpr
    nlinarith
  have hθs : θ * (R + r) = ρ / 2 := by dsimp [θ]; field_simp
  have hax : ‖a - x‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using houter hx
  have hcenter : homothety a (1 - θ) x - x = θ • (a - x) := by
    unfold homothety
    module
  intro y hy
  have hy' : ‖y - homothety a (1 - θ) x‖ < θ * r := by
    exact hy
  constructor
  · have hi := homothety_add_mem ho hc hinner (by linarith : 0 ≤ 1 - θ)
      (by linarith : 1 - θ < 1) hx
      (by simpa only [sub_sub_cancel] using hy')
    simpa only [add_sub_cancel] using hi
  · rw [mem_ball, dist_eq_norm]
    calc
      ‖y - x‖ ≤ ‖y - homothety a (1 - θ) x‖ +
          ‖homothety a (1 - θ) x - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖y - homothety a (1 - θ) x‖ + θ * ‖a - x‖ := by
        rw [hcenter, norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
      _ < θ * r + θ * R := add_lt_add_of_lt_of_le hy' (mul_le_mul_of_nonneg_left hax hθ.le)
      _ = ρ / 2 := by nlinarith [hθs]
      _ < ρ := by linarith

theorem local_volume_lower (ho : IsOpen K) (hc : Convex ℝ K)
    {a x : Space d} {r R ρ : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hx : x ∈ closure K) (hρ : 0 < ρ) (hρs : ρ ≤ R + r) :
    localVolumeConstant d r R * ρ ^ d ≤ volume.real (K ∩ ball x ρ) := by
  have hs : 0 < R + r := by linarith
  have hrad : 0 < ρ / (2 * (R + r)) * r := by positivity
  have hm := measureReal_mono (μ := volume)
    (local_inner_ball ho hc hr hrR hinner houter hx hρ hρs)
    ((isBounded_ball.subset inter_subset_right).measure_lt_top (μ := volume)).ne
  rw [real_volume_ball _ hrad] at hm
  convert hm using 1
  unfold localVolumeConstant
  rw [mul_assoc, ← mul_pow]
  congr 1
  congr 1
  ring

end HotSpots.ConvexDomain

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : BoundedWeight μ)

theorem real_measure_lower [IsFiniteMeasure μ] (s : Set α) :
    (w.lower : ℝ) * μ.real s ≤ w.measure.real s := by
  have h := ENNReal.toReal_mono (measure_ne_top w.measure s) (w.lower_smul_le s)
  simpa only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal] using h

end HotSpots.BoundedWeight

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

theorem weighted_local_volume_lower (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (ho : IsOpen K) (hc : Convex ℝ K)
    {a x : Space d} {r R ρ : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hx : x ∈ closure K) (hρ : 0 < ρ) (hρs : ρ ≤ R + r) :
    (W.lower : ℝ) * localVolumeConstant d r R * ρ ^ d ≤ W.measure.real (K ∩ ball x ρ) := by
  have hw := W.real_measure_lower (K ∩ ball x ρ)
  rw [measureReal_restrict_apply (ho.measurableSet.inter measurableSet_ball),
    inter_eq_left.mpr inter_subset_left] at hw
  have hv := mul_le_mul_of_nonneg_left
    (local_volume_lower ho hc hr hrR hinner houter hx hρ hρs) W.lower.coe_nonneg
  simpa only [mul_assoc] using hv.trans hw

theorem normalized_local_volume_lower (W : BoundedWeight (volume.restrict K))
    [IsFiniteMeasure (volume.restrict K)] (hK : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hc : Convex ℝ K)
    {a x : Space d} {r R ρ : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hx : x ∈ closure K) (hρ : 0 < ρ) (hρs : ρ ≤ R + r) :
    ((W.lower : ℝ) * localVolumeConstant d r R / W.measure.real univ) * ρ ^ d ≤
      (W.normalize hK).measure.real (K ∩ ball x ρ) := by
  have hw := mul_le_mul_of_nonneg_left
    (weighted_local_volume_lower W ho hc hr hrR hinner houter hx hρ hρs)
    (inv_nonneg.mpr (measureReal_nonneg (μ := W.measure) (s := univ)))
  rw [W.measure_normalize]
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  convert hw using 1 <;> first | rfl | (simp only [measureReal_def]; ring)

end HotSpots.ConvexDomain
