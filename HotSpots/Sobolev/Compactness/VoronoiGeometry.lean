import HotSpots.Sobolev.Compactness.ConvexLocalVolume

/-! Strict Voronoi cells in the original Euclidean space: geometry and null ties. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped Topology

namespace HotSpots.ConvexDomain

variable {d : ℕ}

theorem dist_lt_dist_iff_inner (x a b : Space d) :
    dist x a < dist x b ↔ inner ℝ (b - a) x < (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2 := by
  have ha : dist x a ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x a + ‖a‖ ^ 2 := norm_sub_sq_real x a
  have hb : dist x b ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x b + ‖b‖ ^ 2 := norm_sub_sq_real x b
  rw [inner_sub_left, real_inner_comm x b, real_inner_comm x a]
  constructor
  · intro h
    have hsq := (sq_lt_sq₀ (dist_nonneg (x := x) (y := a))
      (dist_nonneg (x := x) (y := b))).mpr h
    linarith
  · intro h
    apply (sq_lt_sq₀ (dist_nonneg (x := x) (y := a)) (dist_nonneg (x := x) (y := b))).mp
    linarith

theorem dist_eq_dist_iff_inner (x a b : Space d) :
    dist x a = dist x b ↔ inner ℝ (b - a) x = (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2 := by
  have ha : dist x a ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x a + ‖a‖ ^ 2 := norm_sub_sq_real x a
  have hb : dist x b ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x b + ‖b‖ ^ 2 := norm_sub_sq_real x b
  rw [inner_sub_left, real_inner_comm x b, real_inner_comm x a]
  constructor
  · intro h
    rw [h] at ha
    linarith
  · intro h
    nlinarith [dist_nonneg (x := x) (y := a), dist_nonneg (x := x) (y := b)]

theorem convex_distance_halfspace (a b : Space d) :
    Convex ℝ {x : Space d | dist x a < dist x b} := by
  simp_rw [dist_lt_dist_iff_inner]
  exact convex_halfSpace_lt (innerSL ℝ (b - a)).toLinearMap.isLinear _

theorem volume_tie_zero {a b : Space d} (hab : a ≠ b) :
    volume {x : Space d | dist x a = dist x b} = 0 := by
  let L : Space d →L[ℝ] ℝ := innerSL ℝ (b - a)
  let H : AffineSubspace ℝ (Space d) :=
    (affineSpan ℝ ({(‖b‖ ^ 2 - ‖a‖ ^ 2) / 2} : Set ℝ)).comap L.toLinearMap.toAffineMap
  have heq : (H : Set (Space d)) = {x | dist x a = dist x b} := by
    ext x
    change L x ∈ affineSpan ℝ ({(‖b‖ ^ 2 - ‖a‖ ^ 2) / 2} : Set ℝ) ↔ _
    rw [AffineSubspace.mem_affineSpan_singleton]
    exact (dist_eq_dist_iff_inner x a b).symm
  rw [← heq]
  apply Measure.addHaar_affineSubspace volume H
  intro htop
  have ha : a ∈ (H : Set (Space d)) := by simp [htop]
  rw [heq] at ha
  exact hab (dist_eq_zero.mp (by simpa only [mem_ofPred_eq, dist_self] using ha.symm))

variable {ι : Type*} [Fintype ι] (K : Set (Space d)) (c : ι → Space d)

def voronoiCell (i : ι) : Set (Space d) :=
  K ∩ {x | ∀ j, i ≠ j → dist x (c i) < dist x (c j)}

omit [Fintype ι] in
theorem voronoiCell_subset (i : ι) : voronoiCell K c i ⊆ K := inter_subset_left

omit [Fintype ι] in
theorem voronoiCell_eq_inter (i : ι) :
    voronoiCell K c i = K ∩ ⋂ j, ⋂ (_ : i ≠ j), {x | dist x (c i) < dist x (c j)} := by
  ext x
  simp only [voronoiCell, mem_inter_iff, mem_ofPred_eq, mem_iInter]

theorem voronoiCell_open (ho : IsOpen K) (i : ι) : IsOpen (voronoiCell K c i) := by
  rw [voronoiCell_eq_inter]
  exact ho.inter (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

omit [Fintype ι] in
theorem voronoiCell_convex (hc : Convex ℝ K) (i : ι) : Convex ℝ (voronoiCell K c i) := by
  rw [voronoiCell_eq_inter]
  exact hc.inter (convex_iInter fun j => convex_iInter fun _ => convex_distance_halfspace _ _)

omit [Fintype ι] in
theorem voronoiCell_disjoint : Pairwise (fun i j => Disjoint (voronoiCell K c i) (voronoiCell K c j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  exact (hx.2 j hij).asymm (hy.2 i hij.symm)

omit [Fintype ι] in
theorem ball_inter_subset_voronoiCell {ε : ℝ}
    (hsep : Pairwise (fun i j => ε ≤ dist (c i) (c j))) (i : ι) :
    K ∩ ball (c i) (ε / 2) ⊆ voronoiCell K c i := by
  intro x hx
  refine ⟨hx.1, fun j hij => ?_⟩
  have hx' : dist x (c i) < ε / 2 := hx.2
  have ht := dist_triangle (c i) x (c j)
  rw [dist_comm (c i) x] at ht
  linarith [hsep hij]

omit [Fintype ι] in
theorem voronoiCell_subset_closedBall {ε : ℝ}
    (hcover : ∀ x ∈ K, ∃ j, dist x (c j) ≤ ε) (i : ι) :
    voronoiCell K c i ⊆ closedBall (c i) ε := by
  intro x hx
  obtain ⟨j, hj⟩ := hcover x hx.1
  by_cases hij : i = j
  · simpa only [mem_closedBall, hij] using hj
  · exact (hx.2 j hij).le.trans hj

omit [Fintype ι] in
theorem voronoiCell_diameter {ε : ℝ}
    (hcover : ∀ x ∈ K, ∃ j, dist x (c j) ≤ ε) (i : ι) :
    ∀ x ∈ voronoiCell K c i, ∀ y ∈ voronoiCell K c i, dist x y ≤ 2 * ε := by
  intro x hx y hy
  have hx' : dist x (c i) ≤ ε := voronoiCell_subset_closedBall K c hcover i hx
  have hy' : dist y (c i) ≤ ε := voronoiCell_subset_closedBall K c hcover i hy
  have ht := dist_triangle x (c i) y
  rw [dist_comm (c i) y] at ht
  linarith

theorem voronoiCell_ae_cover [Nonempty ι] (hinj : Function.Injective c) :
    ∀ᵐ x ∂volume, x ∈ K → ∃ i, x ∈ voronoiCell K c i := by
  classical
  have ht (i j : ι) : ∀ᵐ x ∂volume, i ≠ j → dist x (c i) ≠ dist x (c j) := by
    by_cases hij : i = j
    · simp [hij]
    · have hz := volume_tie_zero (hinj.ne hij)
      have hne : ∀ᵐ x ∂volume, dist x (c i) ≠ dist x (c j) := by
        rw [ae_iff]
        simpa only [not_not] using hz
      exact hne.mono fun _ hx _ => hx
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (ht i))
  filter_upwards [hall] with x hx
  intro hxK
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => dist x (c j))
    Finset.univ_nonempty
  refine ⟨i, hxK, fun j hij => ?_⟩
  exact lt_of_le_of_ne (hi j (Finset.mem_univ j)) (hx i j hij)

end HotSpots.ConvexDomain
