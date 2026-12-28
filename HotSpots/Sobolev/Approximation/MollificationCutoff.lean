import HotSpots.Sobolev.Approximation.DomainMollification

/-! A smooth interior cutoff is identically one on all sufficiently small convolution
balls meeting a fixed compact set; the localized convolutions agree on neighborhoods. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Manifold

namespace HotSpots.Mollification

variable {d : ℕ} {S O : Set (Space d)}

theorem exists_compact_cutoff (hS : IsCompact S) (hO : IsOpen O)
    (hb : Bornology.IsBounded O) (hSO : S ⊆ O) :
    ∃ χ : Space d → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ cthickening δ S, χ x = 1 := by
  obtain ⟨φ, hzero, hone, hrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, Space d)) hO.isClosed_compl hS.isClosed
    (disjoint_compl_left_iff_subset.mpr hSO) (n := (⊤ : ℕ∞))
  have hsupp : tsupport (fun x => φ x) ⊆ O := by
    intro x hx
    by_contra hxO
    have hz : (fun y => φ y) =ᶠ[𝓝 x] 0 := mem_nhdsSet_iff_forall.mp hzero x hxO
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  have hc : HasCompactSupport (fun x => φ x) :=
    isCompact_of_isClosed_isBounded isClosed_closure (hb.subset hsupp)
  have hi : S ⊆ interior {x | φ x = 1} := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hone x hx)
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open isOpen_interior hi
  exact ⟨φ, φ.contMDiff.contDiff, hc, hsupp, hrange, δ, hδ,
    fun x hx => (interior_subset : interior {x | φ x = 1} ⊆ {x | φ x = 1}) (hsub hx)⟩

theorem mollify_cutoff_eq (hO : MeasurableSet O) {ρ χ f : Space d → ℝ} (x : Space d)
    (hone : ∀ y ∈ tsupport (fun y => ρ (x - y)), χ y = 1) :
    mollify O ρ (fun y => χ y * f y) x = mollify O ρ f x := by
  rw [mollify_integral hO, mollify_integral hO]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change χ y * f y * ρ (x - y) = f y * ρ (x - y)
  by_cases hy : y ∈ tsupport (fun y => ρ (x - y))
  · rw [hone y hy, one_mul]
  · have hz : ρ (x - y) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => ρ (x - y)) hy
    rw [hz, mul_zero, mul_zero]

theorem eventually_mollify_cutoff_eq_nhds (hO : MeasurableSet O)
    {χ f : Space d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hone : ∀ x ∈ cthickening δ S, χ x = 1) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ S,
      mollify O (ProbabilityKernel.ofBump (bump d j)) (fun y => χ y * f y)
        =ᶠ[𝓝 x] mollify O (ProbabilityKernel.ofBump (bump d j)) f := by
  filter_upwards [(bump_rOut_tendsto d).eventually (gt_mem_nhds (half_pos hδ))]
    with j hj x hx
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with z hz
  apply mollify_cutoff_eq hO z
  intro y hy
  have hs : tsupport (ProbabilityKernel.ofBump (bump d j)) ⊆
      closedBall (0 : Space d) (bump d j).rOut := by rw [ProbabilityKernel.ofBump_tsupport]
  have hyz : dist y z ≤ (bump d j).rOut := translated_kernel_support hs z hy
  have hzx : dist z x < δ / 2 := hz
  apply hone y
  apply mem_cthickening_of_dist_le y x δ S hx
  have hd := dist_triangle y z x
  linarith

end HotSpots.Mollification
