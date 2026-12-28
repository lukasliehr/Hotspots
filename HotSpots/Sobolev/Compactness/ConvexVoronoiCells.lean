import HotSpots.Sobolev.Compactness.FiniteSeparatedCover
import HotSpots.Sobolev.Compactness.VoronoiGeometry

/-! Actual finite convex averaging cells with uniform positive normalized weighted mass. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace HotSpots.ConvexDomain

def cellMassConstant (d : ℕ) (r R m Z : ℝ) : ℝ :=
  (m * volume.real (ball (0 : Space d) 1) / Z) * (r / (4 * (R + r))) ^ d

theorem cellMassConstant_pos {d : ℕ} {r R m Z : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hm : 0 < m) (hZ : 0 < Z) :
    0 < cellMassConstant d r R m Z := by
  have hs : 0 < R + r := by linarith
  unfold cellMassConstant
  exact mul_pos (div_pos (mul_pos hm unit_ball_volume_pos) hZ)
    (pow_pos (div_pos hr (by positivity)) _)

theorem half_radius_mass_constant (d : ℕ) (r R m Z ε : ℝ) :
    (m * localVolumeConstant d r R / Z) * (ε / 2) ^ d =
      cellMassConstant d r R m Z * ε ^ d := by
  have hp : (r / (2 * (R + r))) ^ d * (ε / 2) ^ d =
      (r / (4 * (R + r))) ^ d * ε ^ d := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold localVolumeConstant cellMassConstant
  calc
    _ = (m * volume.real (ball (0 : Space d) 1) / Z) *
        ((r / (2 * (R + r))) ^ d * (ε / 2) ^ d) := by ring
    _ = _ := by rw [hp]; ring

variable {d : ℕ} {K : Set (Space d)}
variable (W : BoundedWeight (volume.restrict K)) [IsFiniteMeasure (volume.restrict K)]
variable (hK : volume.restrict K ≠ 0)

theorem voronoiCell_mass_lower {ι : Type*} [Fintype ι] (c : ι → Space d)
    (ho : IsOpen K) (hc : Convex ℝ K)
    {a : Space d} {r R ε : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hcenters : ∀ i, c i ∈ closure K) (hε : 0 < ε) (hεs : ε ≤ R + r)
    (hsep : Pairwise (fun i j => ε ≤ dist (c i) (c j))) (i : ι) :
    cellMassConstant d r R W.lower (W.measure.real univ) * ε ^ d ≤
      (W.normalize hK).measure.real (voronoiCell K c i) := by
  have hl := normalized_local_volume_lower W hK ho hc hr hrR hinner houter (hcenters i)
    (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ R + r)
  rw [half_radius_mass_constant] at hl
  exact hl.trans (measureReal_mono (ball_inter_subset_voronoiCell K c hsep i))

/-- The centers are constructed from compactness; all cell conclusions follow for this witness. -/
theorem exists_convex_voronoi_cells (ho : IsOpen K) (hc : Convex ℝ K)
    {a : Space d} {r R ε : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (hε : 0 < ε) (hεs : ε ≤ R + r) :
    ∃ C : Finset (Space d), C.Nonempty ∧ (↑C : Set (Space d)) ⊆ closure K ∧
      (∀ i : C, IsOpen (voronoiCell K (fun j : C => (j : Space d)) i) ∧
        Convex ℝ (voronoiCell K (fun j : C => (j : Space d)) i) ∧
        (voronoiCell K (fun j : C => (j : Space d)) i).Nonempty ∧
        voronoiCell K (fun j : C => (j : Space d)) i ⊆ K ∧
        (∀ x ∈ voronoiCell K (fun j : C => (j : Space d)) i,
          ∀ y ∈ voronoiCell K (fun j : C => (j : Space d)) i, dist x y ≤ 2 * ε) ∧
        cellMassConstant d r R W.lower (W.measure.real univ) * ε ^ d ≤
          (W.normalize hK).measure.real (voronoiCell K (fun j : C => (j : Space d)) i)) ∧
      Pairwise (fun i j : C => Disjoint (voronoiCell K (fun k : C => (k : Space d)) i)
        (voronoiCell K (fun k : C => (k : Space d)) j)) ∧
      (∀ᵐ x ∂volume.restrict K, ∃ i : C, x ∈ voronoiCell K (fun j : C => (j : Space d)) i) ∧
      (∀ᵐ x ∂(W.normalize hK).measure, ∃ i : C,
        x ∈ voronoiCell K (fun j : C => (j : Space d)) i) := by
  classical
  have hb : Bornology.IsBounded (closure K) := isBounded_closedBall.subset houter
  have hn : K.Nonempty := (nonempty_ball.mpr hr).mono hinner
  obtain ⟨C, hC, hnC, hsep, hcover⟩ := exists_finite_separated_cover
    (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb⟩) (hn.mono subset_closure) hε
  let c : C → Space d := fun i => i
  let : Nonempty C := ⟨⟨hnC.choose, hnC.choose_spec⟩⟩
  have hcC : ∀ i, c i ∈ closure K := fun i => hC i.property
  have hsC : Pairwise (fun i j => ε ≤ dist (c i) (c j)) := by
    intro i j hij
    exact (hsep i.property j.property (fun h => hij (Subtype.ext h))).le
  have hvC : ∀ x ∈ K, ∃ j, dist x (c j) ≤ ε := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := hcover x (subset_closure hx)
    exact ⟨⟨y, hy⟩, hd⟩
  have hm (i : C) := voronoiCell_mass_lower W hK c ho hc hr hrR hinner houter hcC hε hεs hsC i
  have hZ : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hK) W.mass_lt_top.ne
  have hconst : 0 < cellMassConstant d r R W.lower (W.measure.real univ) :=
    cellMassConstant_pos hr hrR (by exact_mod_cast W.lower_pos) hZ
  have hne (i : C) : (voronoiCell K c i).Nonempty := by
    by_contra he
    have he' := Set.not_nonempty_iff_eq_empty.mp he
    have hm' := hm i
    rw [he', measureReal_empty] at hm'
    exact (not_le_of_gt (mul_pos hconst (pow_pos hε d))) hm'
  have hcov : ∀ᵐ x ∂volume.restrict K, ∃ i : C, x ∈ voronoiCell K c i := by
    filter_upwards [ae_restrict_of_ae (voronoiCell_ae_cover K c Subtype.val_injective),
      ae_restrict_mem ho.measurableSet] with x hx hxK
    exact hx hxK
  refine ⟨C, hnC, hC, ?_, voronoiCell_disjoint K c, hcov,
    (W.normalize hK).ae_iff.mpr hcov⟩
  intro i
  exact ⟨voronoiCell_open K c ho i, voronoiCell_convex K c hc i, hne i,
    voronoiCell_subset K c i, voronoiCell_diameter K c hvC i, hm i⟩

end HotSpots.ConvexDomain
