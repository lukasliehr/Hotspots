import HotSpots.Sobolev.Compactness.WeightedCellPoincare
import HotSpots.Sobolev.Compactness.ConvexVoronoiCells
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! The constructed convex averaging operators satisfy the two estimates leading to Nash. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal ENNReal

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (W : BoundedWeight μ)

theorem scale_bound_ratio (c : ℝ≥0) (hc : 0 < c) :
    ((W.scale c hc).upper : ℝ) / (W.scale c hc).lower = (W.upper : ℝ) / W.lower := by
  change ((c : ℝ) * (W.upper : ℝ)) / ((c : ℝ) * (W.lower : ℝ)) = _
  exact mul_div_mul_left _ _ (by exact_mod_cast hc.ne')

theorem normalize_bound_ratio [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    ((W.normalize hμ).upper : ℝ) / (W.normalize hμ).lower = (W.upper : ℝ) / W.lower :=
  W.scale_bound_ratio _ _

end HotSpots.BoundedWeight

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}
variable (W : WeightedSobolev.Weight K) [IsFiniteMeasure (volume.restrict K)]

def averagingEnergyConstant : ℝ := (2 : ℝ) ^ (d + 1) * ((W.upper : ℝ) / W.lower)

omit [IsFiniteMeasure (volume.restrict K)] in
theorem averagingEnergyConstant_pos (hμ : volume.restrict K ≠ 0) :
    0 < averagingEnergyConstant W := by
  let : NeZero (volume.restrict K) := ⟨hμ⟩
  have hl : 0 < (W.lower : ℝ) := by exact_mod_cast W.lower_pos
  have hu : 0 < (W.upper : ℝ) := by
    obtain ⟨x, hx⟩ := (W.lower_bound.and W.upper_bound).exists
    exact hl.trans_le (by exact_mod_cast hx.1.trans hx.2)
  exact mul_pos (by positivity) (div_pos hu hl)

variable {ι : Type*} [Fintype ι] (U : ι → Set (Space d))
variable (hU : ∀ i, IsOpen (U i)) (hUK : ∀ i, U i ⊆ K)
variable (hUc : ∀ i, Convex ℝ (U i)) (hUn : ∀ i, (U i).Nonempty)
variable (hdis : Pairwise (fun i j => Disjoint (U i) (U j)))
variable (hcover : ∀ᵐ x ∂W.measure, ∃ i, x ∈ U i)

include hUK hUc hUn hdis hcover in
theorem averaging_error_bound (hb : Bornology.IsBounded K) {ε : ℝ}
    (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ 2 * ε)
    (u : WeightedSobolev.graph W) :
    ‖WeightedSobolev.scalarMap W u - FiniteAveraging.averaging W.measure U
      (fun i => (hU i).measurableSet) (WeightedSobolev.scalarMap W u)‖ ^ 2 ≤
      averagingEnergyConstant W * ε ^ 2 * WeightedSobolev.energy W u u := by
  rw [FiniteAveraging.norm_error_sq _ _ _ hdis hcover]
  calc
    _ ≤ ∑ i, averagingEnergyConstant W * ε ^ 2 *
        ∫ x in U i, ‖WeightedSobolev.gradientMap W u x‖ ^ 2 ∂W.measure := by
      apply Finset.sum_le_sum
      intro i _
      have hp := weighted_subcell_poincare W (hUK i) (hU i)
        (hb.subset (hUK i)) (hUc i) (hUn i)
        ((WeightedSobolev.hasH1Gradient W u).restrict (hUK i)) (hdiam i)
      have hcoef : ((W.upper : ℝ) / W.lower) * ((2 : ℝ) ^ d / 2) * (2 * ε) ^ 2 =
          averagingEnergyConstant W * ε ^ 2 := by
        unfold averagingEnergyConstant
        rw [pow_succ]
        ring
      rw [hcoef] at hp
      exact hp
    _ = _ := by
      rw [← Finset.mul_sum, ← FiniteAveraging.integral_partition W.measure U
        (fun i => (hU i).measurableSet) hdis hcover
        (Lp.memLp (WeightedSobolev.gradientMap W u)).norm.integrable_sq,
        ← BoundedWeight.l2_norm_sq_integral]
      rw [WeightedSobolev.energy, real_inner_self_eq_norm_sq]

end HotSpots.ConvexDomain

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}
variable (W : WeightedSobolev.Weight K) [IsFiniteMeasure (volume.restrict K)]

/-- Choose the actual finite Voronoi average and obtain all three estimates with the written constants. -/
theorem exists_averaging_nash (hK : volume.restrict K ≠ 0) (ho : IsOpen K) (hc : Convex ℝ K)
    {a : Space d} {r R ε : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hε : 0 < ε) (hεs : ε ≤ R + r) :
    ∃ P : WeightedSobolev.ScalarL2 (W.normalize hK) →L[ℝ]
        WeightedSobolev.ScalarL2 (W.normalize hK),
      (∀ f, ‖P f‖ ^ 2 ≤
        (cellMassConstant d r R W.lower (W.measure.real univ))⁻¹ * (ε ^ d)⁻¹ *
          (∫ x, ‖f x‖ ∂(W.normalize hK).measure) ^ 2) ∧
      (∀ u : WeightedSobolev.graph (W.normalize hK),
        ‖WeightedSobolev.scalarMap (W.normalize hK) u - P (WeightedSobolev.scalarMap (W.normalize hK) u)‖ ^ 2 ≤
          averagingEnergyConstant W * ε ^ 2 * WeightedSobolev.energy (W.normalize hK) u u) ∧
      (∀ u : WeightedSobolev.graph (W.normalize hK),
        ‖WeightedSobolev.scalarMap (W.normalize hK) u‖ ^ 2 ≤
          averagingEnergyConstant W * ε ^ 2 * WeightedSobolev.energy (W.normalize hK) u u +
            (cellMassConstant d r R W.lower (W.measure.real univ))⁻¹ * (ε ^ d)⁻¹ *
              (∫ x, ‖WeightedSobolev.scalarMap (W.normalize hK) u x‖ ∂(W.normalize hK).measure) ^ 2) := by
  classical
  obtain ⟨C, _, _, hcell, hdis, _, hcover⟩ :=
    exists_convex_voronoi_cells W hK ho hc hr hrR hinner houter hε hεs
  let U : C → Set (Space d) := voronoiCell K (fun j : C => (j : Space d))
  have hU (i : C) : IsOpen (U i) := (hcell i).1
  have hUc (i : C) : Convex ℝ (U i) := (hcell i).2.1
  have hUn (i : C) : (U i).Nonempty := (hcell i).2.2.1
  have hUK (i : C) : U i ⊆ K := (hcell i).2.2.2.1
  have hdiam (i : C) : ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ 2 * ε := (hcell i).2.2.2.2.1
  have hmass (i : C) : cellMassConstant d r R W.lower (W.measure.real univ) * ε ^ d ≤
      (W.normalize hK).measure.real (U i) := (hcell i).2.2.2.2.2
  let P := FiniteAveraging.averaging (W.normalize hK).measure U (fun i => (hU i).measurableSet)
  have hZ : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hK) W.mass_lt_top.ne
  have hb : 0 < cellMassConstant d r R W.lower (W.measure.real univ) :=
    cellMassConstant_pos hr hrR (by exact_mod_cast W.lower_pos) hZ
  have hL1 (f : WeightedSobolev.ScalarL2 (W.normalize hK)) : ‖P f‖ ^ 2 ≤
      (cellMassConstant d r R W.lower (W.measure.real univ))⁻¹ * (ε ^ d)⁻¹ *
        (∫ x, ‖f x‖ ∂(W.normalize hK).measure) ^ 2 := by
    have h := FiniteAveraging.norm_averaging_l1_bound (W.normalize hK).measure U
      (fun i => (hU i).measurableSet) hdis hcover (mul_pos hb (pow_pos hε d)) hmass f
    simpa only [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h
  have hnorm : averagingEnergyConstant (W.normalize hK) = averagingEnergyConstant W := by
    unfold averagingEnergyConstant
    rw [W.normalize_bound_ratio]
  have herror (u : WeightedSobolev.graph (W.normalize hK)) :
      ‖WeightedSobolev.scalarMap (W.normalize hK) u - P (WeightedSobolev.scalarMap (W.normalize hK) u)‖ ^ 2 ≤
        averagingEnergyConstant W * ε ^ 2 * WeightedSobolev.energy (W.normalize hK) u u := by
    have hbK : Bornology.IsBounded K := isBounded_closedBall.subset (subset_closure.trans houter)
    have h := averaging_error_bound (W.normalize hK) U hU hUK hUc hUn hdis hcover hbK hdiam u
    rwa [hnorm] at h
  refine ⟨P, hL1, herror, fun u => ?_⟩
  rw [FiniteAveraging.norm_sq_decomposition (W.normalize hK).measure U
    (fun i => (hU i).measurableSet) hdis hcover]
  exact add_le_add (herror u) (hL1 (WeightedSobolev.scalarMap (W.normalize hK) u))

end HotSpots.ConvexDomain
