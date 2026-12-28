import HotSpots.Regularity.SmoothHeat.RegularSublevelTruncation
import HotSpots.Heat.Semigroup.NeumannStepBounds

/-! Negative-part testing proves the actual resolvent order bound on
bounded regular sublevels, including nonconvex ones. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeightedSobolev
variable {n : ℕ} {q : Space (n + 1) → ℝ} {c : ℝ}
  (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
  (hr : ∀ x, q x = c → gradient q x ≠ 0)
  (W : Weight {y | q y < c})
include hq hb hr

theorem regular_sublevel_step_nonnegative (a : ℝ) (ha : 0 < a) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, 0 ≤ neumannStep W a ha f x := by
  let u := neumannStepLift W a ha f
  have hneg := (hasH1Gradient W u).regular_sublevel_negative_part hq hb hr
  let v := ofHasH1Gradient W hneg
  have hs : scalarMap W v =ᵐ[W.measure] fun x => max (-scalarMap W u x) 0 :=
    scalar_ofHasH1Gradient W hneg
  have hg : gradientMap W v =ᵐ[W.measure]
      fun x => if scalarMap W u x < 0 then -gradientMap W u x else 0 :=
    gradient_ofHasH1Gradient W hneg
  have he := neumannStep_variational W a ha f v
  change inner ℝ (scalarMap W u) (scalarMap W v) + a * energy W u v = inner ℝ f (scalarMap W v) at he
  have hi : inner ℝ (scalarMap W u) (scalarMap W v) = -‖scalarMap W v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := scalarMap W v), L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    by_cases hneg : scalarMap W u x < 0
    · rw [max_eq_left (neg_pos.mpr hneg).le]
      ring
    · rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt hneg))]
      ring
  have hE : energy W u v = -energy W v v := by
    rw [energy_integral, energy_integral, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
    split_ifs <;> simp
  have hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x := by
    filter_upwards [hs] with x hx
    rw [hx]
    exact le_max_right _ _
  have hp := OrderL2.inner_nonneg f (scalarMap W v) hf hv
  rw [hi, hE] at he
  have hzsq : ‖scalarMap W v‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖scalarMap W v‖, mul_nonneg ha.le (energy_nonneg W v)]
  have hz : scalarMap W v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzsq)
  have hae : scalarMap W v =ᵐ[W.measure] fun _ => 0 := by
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hs, hae] with x hx hzero
  have hm : max (-scalarMap W u x) 0 = 0 := hx.symm.trans hzero
  have hle := (le_max_left (-scalarMap W u x) 0).trans_eq hm
  change 0 ≤ scalarMap W u x
  linarith

theorem regular_sublevel_step_order (a : ℝ) (ha : 0 < a) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, neumannStep W a ha f x ≤ neumannStep W a ha g x := by
  have hd : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := regular_sublevel_step_nonnegative hq hb hr W a ha (g - f) hd
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (neumannStep W a ha g) (neumannStep W a ha f)] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem regular_sublevel_step_norm_le (hn : ({y | q y < c} : Set _).Nonempty)
    (a : ℝ) (ha : 0 < a) (f : ScalarL2 W) (B : ℝ)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ B) :
    ∀ᵐ x ∂W.measure, ‖neumannStep W a ha f x‖ ≤ B := by
  let : IsFiniteMeasure (volume.restrict {y | q y < c}) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have ho : IsOpen {y | q y < c} := isOpen_lt hq.continuous continuous_const
  have hupper : ∀ᵐ x ∂W.measure, f x ≤ (B • FiniteMean.oneL2 W.measure) x := by
    filter_upwards [hf, OrderL2.smul_one_ae W.measure B] with x hx h1
    rw [h1]
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).2
  have hlower : ∀ᵐ x ∂W.measure, ((-B) • FiniteMean.oneL2 W.measure) x ≤ f x := by
    filter_upwards [hf, OrderL2.smul_one_ae W.measure (-B)] with x hx h1
    rw [h1]
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hx)).1
  have hu := regular_sublevel_step_order hq hb hr W a ha f _ hupper
  have hl := regular_sublevel_step_order hq hb hr W a ha _ f hlower
  rw [neumannStep_constant W ho hn] at hu hl
  filter_upwards [hu, hl, OrderL2.smul_one_ae W.measure B,
    OrderL2.smul_one_ae W.measure (-B)] with x hx hy hB hnB
  rw [hB] at hx
  rw [hnB] at hy
  simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨hy, hx⟩

end HotSpots.WeightedSobolev
