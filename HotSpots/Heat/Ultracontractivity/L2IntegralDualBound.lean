import HotSpots.Heat.Semigroup.OrderL2L1

/-! A bound against every L2 test's L1 norm gives an actual essential supremum bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.OrderL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem ae_upper_of_pairing (v : Lp ℝ 2 μ) (K : ℝ)
    (hB : ∀ h : Lp ℝ 2 μ, inner ℝ v h ≤ K * ∫ x, ‖h x‖ ∂μ) :
    ∀ᵐ x ∂μ, v x ≤ K := by
  let hp : MemLp (fun x => max (v x - K) 0) 2 μ := ((Lp.memLp v).sub (memLp_const K)).pos_part
  let h : Lp ℝ 2 μ := hp.toLp (fun x => max (v x - K) 0)
  have hre : h =ᵐ[μ] (fun x => max (v x - K) 0) := hp.coeFn_toLp
  have hi : Integrable (fun x => ‖h x‖) μ := ((Lp.memLp h).integrable (by norm_num)).norm
  have hprod : inner ℝ v h - K * (∫ x, ‖h x‖ ∂μ) = ∫ x, (h x) ^ 2 ∂μ := by
    rw [L2.inner_def, ← integral_const_mul,
      ← integral_sub (L2.integrable_inner v h) (hi.const_mul K)]
    apply integral_congr_ae
    filter_upwards [hre] with x hx
    have hnn : 0 ≤ h x := hx ▸ le_max_right _ _
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hx]
    by_cases hs : 0 ≤ v x - K
    · rw [max_eq_left hs]
      ring
    · rw [max_eq_right (le_of_not_ge hs)]
      ring
  have hsqint : (∫ x, (h x) ^ 2 ∂μ) ≤ 0 := by
    rw [← hprod]
    linarith [hB h]
  have hsq : ‖h‖ ^ 2 ≤ 0 := by
    rw [BoundedWeight.l2_norm_sq_integral]
    simpa only [Real.norm_eq_abs, sq_abs] using hsqint
  have hz : h = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg h])
  have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hz
  filter_upwards [hre, hzero] with x hx hx0
  have he : max (v x - K) 0 = 0 := hx.symm.trans hx0
  have hle := le_max_left (v x - K) 0
  rw [he] at hle
  linarith

theorem ae_norm_of_pairing (v : Lp ℝ 2 μ) (K : ℝ)
    (hB : ∀ h : Lp ℝ 2 μ, |inner ℝ v h| ≤ K * ∫ x, ‖h x‖ ∂μ) :
    ∀ᵐ x ∂μ, ‖v x‖ ≤ K := by
  have hu := ae_upper_of_pairing v K (fun h => (le_abs_self _).trans (hB h))
  have hl := ae_upper_of_pairing (-v) K (fun h => by
    rw [inner_neg_left]
    exact (neg_le_abs _).trans (hB h))
  filter_upwards [hu, hl, Lp.coeFn_neg v] with x hx hy hneg
  rw [hneg, Pi.neg_apply] at hy
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, hx⟩

theorem symmetric_two_infinity (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hs : T.IsSymmetric)
    (C : ℝ) (hC : ∀ h : Lp ℝ 2 μ, ‖T h‖ ≤ C * ∫ x, ‖h x‖ ∂μ) (g : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, ‖T g x‖ ≤ C * ‖g‖ := by
  apply ae_norm_of_pairing (T g) (C * ‖g‖)
  intro h
  calc
    |inner ℝ (T g) h| = |inner ℝ g (T h)| := congrArg abs (hs g h)
    _ ≤ ‖g‖ * ‖T h‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖g‖ * (C * ∫ x, ‖h x‖ ∂μ) := mul_le_mul_of_nonneg_left (hC h) (norm_nonneg g)
    _ = _ := by ring

end HotSpots.OrderL2
