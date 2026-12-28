import HotSpots.Sobolev.Compactness.EuclideanGrid
import HotSpots.Sobolev.Compactness.FiniteAveraging

/-! Finite-rank mesh approximations to the scalar inclusion of the actual weak graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.Grid

variable {d : ℕ} {K : Set (Space d)}

abbrev CellIndex (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ) := ↥(cells hb hℓ)

def cellSet (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ) (i : CellIndex hb hℓ) :
    Set (Space d) := cell K ℓ i.val

theorem cellSet_measurable (ho : IsOpen K) (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : CellIndex hb hℓ) : MeasurableSet (cellSet hb hℓ i) := (cell_isOpen ho ℓ i.val).measurableSet

theorem cellSet_disjoint (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Pairwise fun i j : CellIndex hb hℓ => Disjoint (cellSet hb hℓ i) (cellSet hb hℓ j) := by
  intro i j hij
  exact cells_pairwise_disjoint K hℓ (Subtype.val_injective.ne hij)

theorem cellSet_cover (ho : IsOpen K) (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ x ∂volume.restrict K, ∃ i : CellIndex hb hℓ, x ∈ cellSet hb hℓ i := by
  filter_upwards [ae_mem_cell ho.measurableSet hb hℓ] with x hx
  obtain ⟨z, hz, hxz⟩ := hx
  exact ⟨⟨z, hz⟩, hxz⟩

theorem cellSet_restrict (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : CellIndex hb hℓ) :
    (volume.restrict K).restrict (cellSet hb hℓ i) = volume.restrict (cellSet hb hℓ i) :=
  Measure.restrict_restrict_of_subset inter_subset_left

variable [IsFiniteMeasure (volume.restrict K)]

def averaging (ho : IsOpen K) (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Sobolev.ScalarL2 K →L[ℝ] Sobolev.ScalarL2 K :=
  FiniteAveraging.averaging (volume.restrict K) (cellSet hb hℓ) (cellSet_measurable ho hb hℓ)

theorem averaging_norm_le_one (ho : IsOpen K) (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ‖averaging ho hb hℓ‖ ≤ 1 :=
  FiniteAveraging.averaging_norm_le_one _ _ _ (cellSet_disjoint hb hℓ) (cellSet_cover ho hb hℓ)

theorem averaging_isCompactOperator (ho : IsOpen K) (hb : Bornology.IsBounded K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : IsCompactOperator (averaging ho hb hℓ) :=
  FiniteAveraging.averaging_isCompactOperator _ _ _

theorem averaging_error_bound (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : Sobolev.graph K) :
    ‖Sobolev.scalarMap K u - averaging ho hb hℓ (Sobolev.scalarMap K u)‖ ^ 2 ≤
      ((2 : ℝ) ^ d / 2) * d * ℓ ^ 2 * ‖Sobolev.gradientMap K u‖ ^ 2 := by
  rw [averaging, FiniteAveraging.norm_error_sq _ _ _ (cellSet_disjoint hb hℓ) (cellSet_cover ho hb hℓ)]
  calc
    _ ≤ ∑ i : CellIndex hb hℓ, (((2 : ℝ) ^ d / 2) * d * ℓ ^ 2) *
        ∫ x in cellSet hb hℓ i, ‖Sobolev.gradientMap K u x‖ ^ 2 ∂volume.restrict K := by
      apply Finset.sum_le_sum
      intro i _
      rw [cellSet_restrict hb hℓ i]
      have hpair := (Sobolev.hasH1Gradient u).restrict (show cellSet hb hℓ i ⊆ K from inter_subset_left)
      have hp := ConvexDomain.cell_poincare (cell_isOpen ho ℓ i.val) (hb.subset inter_subset_left)
        (cell_convex hc ℓ i.val) ((mem_cells hb hℓ i.val).mp i.property) hpair
        (fun x hx y hy => cube_dist_le hℓ hx.2 hy.2)
      simpa only [cellSet, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_assoc] using hp
    _ = _ := by
      rw [← Finset.mul_sum,
        ← FiniteAveraging.integral_partition (volume.restrict K) (cellSet hb hℓ)
          (cellSet_measurable ho hb hℓ) (cellSet_disjoint hb hℓ) (cellSet_cover ho hb hℓ)
          (Lp.memLp (Sobolev.gradientMap K u)).norm.integrable_sq,
        ← BoundedWeight.l2_norm_sq_integral]

end HotSpots.Grid
