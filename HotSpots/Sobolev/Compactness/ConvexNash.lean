import HotSpots.Sobolev.Compactness.ConvexAveragingNash
import HotSpots.Sobolev.Compactness.NashOptimization

/-! The explicit inhomogeneous Nash inequality on the actual convex Sobolev graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter

namespace HotSpots.Nash

theorem integral_norm_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) (hf : f ≠ 0) : 0 < ∫ x, ‖f x‖ ∂μ := by
  have hn : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg (fun x => norm_nonneg (f x))
  by_contra hp
  have hz : (∫ x, ‖f x‖ ∂μ) = 0 := le_antisymm (not_lt.mp hp) hn
  have hi : Integrable (fun x => ‖f x‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
  have hae : (fun x => ‖f x‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun x => norm_nonneg (f x))) hi).mp hz
  apply hf
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hae] with x hx
  exact norm_eq_zero.mp hx

end HotSpots.Nash

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}
variable (W : WeightedSobolev.Weight K) [IsFiniteMeasure (volume.restrict K)]

def nashConstant (r R : ℝ) : ℝ :=
  (2 * (cellMassConstant d r R W.lower (W.measure.real univ))⁻¹) ^ (2 / (d : ℝ)) *
    max (2 * averagingEnergyConstant W) (((R + r) ^ 2)⁻¹)

theorem nashConstant_pos (hK : volume.restrict K ≠ 0) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) : 0 < nashConstant W r R := by
  have hZ : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hK) W.mass_lt_top.ne
  have hb : 0 < cellMassConstant d r R W.lower (W.measure.real univ) :=
    cellMassConstant_pos hr hrR (by exact_mod_cast W.lower_pos) hZ
  have hs : 0 < R + r := by linarith
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    ((inv_pos.mpr (sq_pos_of_pos hs)).trans_le (le_max_right _ _))

theorem nash_squared (hd : 0 < d) (hK : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hc : Convex ℝ K) {a : Space d} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hinner : ball a r ⊆ K)
    (houter : closure K ⊆ closedBall a R) (u : WeightedSobolev.graph (W.normalize hK)) :
    (‖WeightedSobolev.scalarMap (W.normalize hK) u‖ ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      nashConstant W r R *
        (WeightedSobolev.energy (W.normalize hK) u u + ‖WeightedSobolev.scalarMap (W.normalize hK) u‖ ^ 2) *
        ((∫ x, ‖WeightedSobolev.scalarMap (W.normalize hK) u x‖ ∂(W.normalize hK).measure) ^ 2) ^
          (2 / (d : ℝ)) := by
  let f := WeightedSobolev.scalarMap (W.normalize hK) u
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hE := WeightedSobolev.energy_nonneg (W.normalize hK) u
  have hC := nashConstant_pos W hK hr hrR
  change (‖f‖ ^ 2) ^ (1 + 2 / (d : ℝ)) ≤ nashConstant W r R *
    (WeightedSobolev.energy (W.normalize hK) u u + ‖f‖ ^ 2) *
      ((∫ x, ‖f x‖ ∂(W.normalize hK).measure) ^ 2) ^ (2 / (d : ℝ))
  by_cases hf : f = 0
  · rw [hf, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      Real.zero_rpow (by positivity : 1 + 2 / (d : ℝ) ≠ 0)]
    exact mul_nonneg (mul_nonneg hC.le (add_nonneg hE le_rfl))
      (Real.rpow_nonneg (sq_nonneg _) _)
  · have hX : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have hY : 0 < (∫ x, ‖f x‖ ∂(W.normalize hK).measure) ^ 2 :=
      sq_pos_of_pos (Nash.integral_norm_pos f hf)
    have hZ : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hK) W.mass_lt_top.ne
    have hb : 0 < (cellMassConstant d r R W.lower (W.measure.real univ))⁻¹ :=
      inv_pos.mpr (cellMassConstant_pos hr hrR (by exact_mod_cast W.lower_pos) hZ)
    have hs : 0 < R + r := by linarith
    apply Nash.optimize_averaging hd' hb hs hX hY hE
    intro ε hε hεs
    obtain ⟨P, _, _, hP⟩ := exists_averaging_nash W hK ho hc hr hrR hinner houter hε hεs
    simpa only [Real.rpow_natCast] using hP u

theorem nash_inequality (hd : 0 < d) (hK : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hc : Convex ℝ K) {a : Space d} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hinner : ball a r ⊆ K)
    (houter : closure K ⊆ closedBall a R) (u : WeightedSobolev.graph (W.normalize hK)) :
    ‖WeightedSobolev.scalarMap (W.normalize hK) u‖ ^ (2 + 4 / (d : ℝ)) ≤
      nashConstant W r R *
        (WeightedSobolev.energy (W.normalize hK) u u + ‖WeightedSobolev.scalarMap (W.normalize hK) u‖ ^ 2) *
          (∫ x, ‖WeightedSobolev.scalarMap (W.normalize hK) u x‖ ∂(W.normalize hK).measure) ^ (4 / (d : ℝ)) := by
  have h := nash_squared W hd hK ho hc hr hrR hinner houter u
  let f := WeightedSobolev.scalarMap (W.normalize hK) u
  have hleft : (‖f‖ ^ 2) ^ (1 + 2 / (d : ℝ)) = ‖f‖ ^ (2 + 4 / (d : ℝ)) := by
    rw [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f)]
    congr 1
    ring
  have hright : ((∫ x, ‖f x‖ ∂(W.normalize hK).measure) ^ 2) ^ (2 / (d : ℝ)) =
      (∫ x, ‖f x‖ ∂(W.normalize hK).measure) ^ (4 / (d : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg (fun x => norm_nonneg (f x)))]
    congr 1
    ring
  change (‖f‖ ^ 2) ^ (1 + 2 / (d : ℝ)) ≤ nashConstant W r R *
    (WeightedSobolev.energy (W.normalize hK) u u + ‖f‖ ^ 2) *
      ((∫ x, ‖f x‖ ∂(W.normalize hK).measure) ^ 2) ^ (2 / (d : ℝ)) at h
  rw [hleft, hright] at h
  exact h

end HotSpots.ConvexDomain
