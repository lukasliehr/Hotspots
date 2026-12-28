import HotSpots.Barrel.Geometry.BarrelLogBounds
import HotSpots.Barrel.Geometry.CompactProbabilityDensity
import HotSpots.Barrel.Geometry.NormalizedRatioBounds
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Actual positive barrel densities and their uniform normalized comparison. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Barrel

def polynomialWeight {α : Type*} (p : ℕ) (V : α → ℝ) (x : α) : ℝ := (1 - V x / p) ^ p
def exponentialWeight {α : Type*} (V : α → ℝ) (x : α) : ℝ := Real.exp (-V x)

theorem polynomialWeight_continuousOn {X : Type*} [TopologicalSpace X]
    (p : ℕ) {V : X → ℝ} {S : Set X} (hV : ContinuousOn V S) :
    ContinuousOn (polynomialWeight p V) S :=
  (continuousOn_const.sub (hV.div_const _)).pow p

theorem exponentialWeight_continuousOn {X : Type*} [TopologicalSpace X]
    {V : X → ℝ} {S : Set X} (hV : ContinuousOn V S) :
    ContinuousOn (exponentialWeight V) S := Real.continuous_exp.comp_continuousOn hV.neg

theorem polynomialWeight_pos {α : Type*} {p : ℕ} (hp : 0 < p) {V : α → ℝ}
    {M : ℝ} {x : α} (hx : V x ≤ M) (hMp : 2 * M < (p : ℝ)) (hM : 0 ≤ M) :
    0 < polynomialWeight p V x := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply pow_pos
  have h := (div_lt_one hp').mpr (show V x < (p : ℝ) by linarith)
  linarith

def normalizedWeightRatio {k : ℕ} (p : ℕ) (D : Set (Space k)) (V : Space k → ℝ)
    (x : Space k) : ℝ :=
  (polynomialWeight p V x / ∫ y in D, polynomialWeight p V y) /
    (exponentialWeight V x / ∫ y in D, exponentialWeight V y)

variable {k : ℕ} {D : Set (Space k)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hn : D.Nonempty) {V : Space k → ℝ} (hV : ContinuousOn V (closure D))
  {M : ℝ} (hbound : ∀ x ∈ closure D, 0 ≤ V x ∧ V x ≤ M)

include hn hbound in
theorem potential_upper_nonneg : 0 ≤ M := by
  obtain ⟨x, hx⟩ := hn
  exact (hbound x (subset_closure hx)).1.trans (hbound x (subset_closure hx)).2

include ho hb hn hV hbound in
theorem normalized_densities_probability {p : ℕ} (hp : 0 < p) (hMp : 2 * M < (p : ℝ)) :
    IsProbabilityMeasure ((volume.restrict D).withDensity
      (fun x => ENNReal.ofReal (polynomialWeight p V x / ∫ y in D, polynomialWeight p V y))) ∧
    IsProbabilityMeasure ((volume.restrict D).withDensity
      (fun x => ENNReal.ofReal (exponentialWeight V x / ∫ y in D, exponentialWeight V y))) := by
  constructor
  · exact WeightedSobolev.compact_normalizedDensity_isProbability ho hb hn _
      (polynomialWeight_continuousOn p hV)
      (fun x hx => polynomialWeight_pos hp (hbound x hx).2 hMp (potential_upper_nonneg hn hbound))
  · exact WeightedSobolev.compact_normalizedDensity_isProbability ho hb hn _
      (exponentialWeight_continuousOn hV) (fun _ _ => Real.exp_pos _)

include ho hb hn hV hbound in
theorem normalized_weight_ratio_bounds {p : ℕ} (hp : 0 < p) (hMp : 2 * M < (p : ℝ))
    {x : Space k} (hx : x ∈ closure D) :
    Real.exp (-(M ^ 2 / (p : ℝ))) ≤ normalizedWeightRatio p D V x ∧
      normalizedWeightRatio p D V x ≤ Real.exp (M ^ 2 / (p : ℝ)) := by
  have hM := potential_upper_nonneg hn hbound
  have hpw := polynomialWeight_continuousOn p hV
  have hew := exponentialWeight_continuousOn hV
  have hpp : ∀ x ∈ closure D, 0 < polynomialWeight p V x :=
    fun x hx => polynomialWeight_pos hp (hbound x hx).2 hMp hM
  have hep : ∀ x ∈ closure D, 0 < exponentialWeight V x := fun x _ => Real.exp_pos _
  apply DensityComparison.normalized_integral_ratio (volume.restrict D)
    ((hpw.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
    ((hew.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
    (WeightedSobolev.compact_density_mass_pos ho hb hn _ hpw hpp)
    (WeightedSobolev.compact_density_mass_pos ho hb hn _ hew hep)
    (Eventually.of_forall fun _ => Real.exp_pos _) ?_ (Real.exp_pos _)
    (polynomial_density_ratio hp (hbound x hx).1 (hbound x hx).2 hMp)
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  exact polynomial_density_ratio hp (hbound y (subset_closure hy)).1
    (hbound y (subset_closure hy)).2 hMp

include ho hb hn hV hbound in
theorem normalized_weight_ratio_error {p : ℕ} (hp : 0 < p) (hMp : 2 * M < (p : ℝ))
    {x : Space k} (hx : x ∈ closure D) :
    |normalizedWeightRatio p D V x - 1| ≤ Real.exp (M ^ 2 / (p : ℝ)) - 1 := by
  have h := normalized_weight_ratio_bounds ho hb hn hV hbound hp hMp hx
  have he : 2 ≤ Real.exp (M ^ 2 / (p : ℝ)) + Real.exp (-(M ^ 2 / (p : ℝ))) := by
    linarith [Real.add_one_le_exp (M ^ 2 / (p : ℝ)), Real.add_one_le_exp (-(M ^ 2 / (p : ℝ)))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

include ho hb hn hV hbound in
theorem normalized_weight_ratio_uniform :
    TendstoUniformlyOn (fun p : ℕ => normalizedWeightRatio p D V) (fun _ => 1) atTop (closure D) := by
  have he : Tendsto (fun p : ℕ => Real.exp (M ^ 2 / (p : ℝ)) - 1) atTop (𝓝 0) := by
    have h := ((Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (M ^ 2))).sub_const 1
    simpa only [Real.exp_zero, sub_self, Function.comp_def] using h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [he.eventually (eventually_lt_nhds hε),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2 * M)),
    eventually_gt_atTop (0 : ℕ)] with p hep hMp hp
  intro x hx
  rw [Real.dist_eq, abs_sub_comm (1 : ℝ)]
  exact (normalized_weight_ratio_error ho hb hn hV hbound hp hMp hx).trans_lt hep

end HotSpots.Barrel
