import HotSpots.Wings.Confinement.WingMassMonotonicity
import HotSpots.Wings.Confinement.WingProbability
import HotSpots.Wings.Confinement.WingMassAsymptotics

/-! Bounded probability norm and energy exclude concentration in the actual wings. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

theorem wing_mass_vanishing_along {ι : Type*} {l : Filter ι}
    (e : ι → ℝ) (heℓ : Tendsto e l atTop) (hEV : ConvexOn ℝ univ E)
    (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (F : ∀ i, graph (weight hc hm hM hn hE (e i)))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in l,
      (∫ z, scalarMap (weight hc hm hM hn hE (e i)) (F i) z ^ 2 ∂probability hc hm hM hn hE (e i)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e i)) (F i) z‖ ^ 2 ∂probability hc hm hM hn hE (e i)) ≤ B) :
    Tendsto (fun i => ∫ z in outerDomain n m,
      scalarMap (weight hc hm hM hn hE (e i)) (F i) z ^ 2 ∂probability hc hm hM hn hE (e i)) l (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := hbound
  obtain ⟨C, hC, hPure⟩ := potential_pure_threshold hc hm hM hE.continuous he
  obtain ⟨wm, wp, hwm, hweights⟩ := compact_positive_bounds
    (slab_bounded isBounded_ball).isCompact_closure
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))) (coreDensity E)
    (Real.continuous_exp.comp hE.continuous.neg).continuousOn (fun z _ => Real.exp_pos _)
  have hwp : 0 ≤ wp := by
    obtain ⟨y, hy⟩ := (nonempty_ball.mpr (CoreMarginal.radius_pos hn) : (ball (0 : Space n) (2 * Real.sqrt n)).Nonempty)
    exact (Real.exp_pos _).le.trans (hweights _
      (slab_point_mem_closure (by norm_num : (-4 : ℝ) < 4) ⟨by norm_num, le_rfl⟩ (subset_closure hy))).2
  have hZ := normalization_tendsto hc hm hM hn hE he (fun z hz => hP z (subset_closure hz))
  have hZ0 := coreNormalization_pos hn hE.continuous
  have hZbound : ∀ᶠ ell : ℝ in atTop, normalization E c m ell ≤ coreNormalization E + 1 :=
    (hZ.eventually (gt_mem_nhds (lt_add_one (coreNormalization E)))).mono fun _ h => h.le
  have hcut : ∀ᶠ ell : ℝ in atTop, C / Real.sqrt ell < length m := by
    have ht : Tendsto (fun ell : ℝ => C / Real.sqrt ell) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C
    exact ht.eventually (gt_mem_nhds (length_pos hm))
  let U := B * (coreNormalization E + 1)
  let T := (wp / wm) * ((2 / 4 : ℝ) * U + (8 * 4 : ℝ) * U)
  have hupper : ∀ᶠ i in l,
      scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m) ≤
        ((2 * C + 12) / Real.sqrt (e i)) * T + ((C ^ 2 + 12 * C + 2) / e i) * U := by
    filter_upwards [hbound, heℓ.eventually hZbound, heℓ.eventually hcut,
      heℓ.eventually (eventually_gt_atTop 0)] with i hnorm hZb hcut hell
    have hZp := normalization_pos hc hm hM hn hE (e i)
    have hS : scalarMass hc hm hM hn hE (e i) (F i) (domain n m) ≤ U := by
      have hnorm' := hnorm.1
      rw [probability_integral] at hnorm'
      exact ((div_le_iff₀ hZp).mp hnorm').trans (mul_le_mul_of_nonneg_left hZb hB)
    have hG : gradientEnergyOn hc hm hM hn hE (e i) (F i) (domain n m) ≤ U := by
      have hnorm' := hnorm.2
      rw [probability_integral] at hnorm'
      exact ((div_le_iff₀ hZp).mp hnorm').trans (mul_le_mul_of_nonneg_left hZb hB)
    have htrace : traceMass hc hm hM hn hE (e i) (F i) ≤ T :=
      (traceMass_le_full hc hm hM hn hE (e i) hwm hweights hP (F i)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS (by norm_num))
          (mul_le_mul_of_nonneg_left hG (by norm_num))) (div_nonneg hwp hwm.le))
    have henergy := (axialEnergy_le_full_gradient hc hm hM hn hE (e i) (F i)
      (show outerDomain n m ⊆ domain n m from fun _ hz => hz.1)).trans hG
    exact (wing_mass_energy hc hm hM hn hE hell hC hcut hEV he hP
      (fun x hx y hy => (hPure (e i) hell x hx y hy).1) (F i)).trans
      (add_le_add (mul_le_mul_of_nonneg_left htrace (by positivity))
        (mul_le_mul_of_nonneg_left henergy (by positivity)))
  have ht : Tendsto (fun ell : ℝ => ((2 * C + 12) / Real.sqrt ell) * T +
      ((C ^ 2 + 12 * C + 2) / ell) * U) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, zero_add, Function.comp_def] using
      (((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (2 * C + 12)).mul_const T).add
        ((tendsto_inv_atTop_zero.const_mul (C ^ 2 + 12 * C + 2)).mul_const U)
  have hv : Tendsto (fun i => scalarMass hc hm hM hn hE (e i) (F i) (outerDomain n m)) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => scalarMass_nonneg hc hm hM hn hE (e i) (F i) _) hupper (ht.comp heℓ)
  have hdiv := hv.div (hZ.comp heℓ) hZ0.ne'
  simp only [zero_div] at hdiv
  have houter : MeasurableSet (outerDomain n m) := (domain_open n m).measurableSet.diff isClosed_closure.measurableSet
  exact hdiv.congr (fun i =>
    (probability_setIntegral hc hm hM hn hE (e i) houter (fun _ hz => hz.1)
      (fun z => scalarMap (weight hc hm hM hn hE (e i)) (F i) z ^ 2)).symm)

theorem wing_mass_vanishing (hEV : ConvexOn ℝ univ E)
    (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ell : ℝ in atTop,
      (∫ z, scalarMap (weight hc hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc hm hM hn hE ell) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE ell) (F ell) z‖ ^ 2 ∂probability hc hm hM hn hE ell) ≤ B) :
    Tendsto (fun ell : ℝ => ∫ z in outerDomain n m,
      scalarMap (weight hc hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc hm hM hn hE ell) atTop (𝓝 0) :=
  wing_mass_vanishing_along hc hm hM hn hE id tendsto_id hEV he hP F hbound

end HotSpots.Wing
