import HotSpots.Foundations.IntervalFirstCosine
import HotSpots.Foundations.TranslationEigen
import HotSpots.Foundations.RealConvexInterval

/-! The interval cosine characterization applies to the unchanged source
predicate and to every continuous representative on the closed interval. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Interval
open WeightedSobolev RealLine

theorem oneWeight_measure {A : ℝ} (hA : 0 < A) :
    (oneWeight hA).measure = volume.restrict (domain A) := by
  simp [BoundedWeight.measure, oneWeight, continuousWeight]

theorem oneWeight_eigen_iff {A : ℝ} (hA : 0 < A) {μ : ℝ} {f : Space 1 → ℝ} :
    Weighted.IsEigenfunction (oneWeight hA) μ f ↔ IsNeumannEigenfunction (domain A) μ f := by
  unfold Weighted.IsEigenfunction IsNeumannEigenfunction
  rw [oneWeight_measure]

theorem source_first_value_eq {A : ℝ} (hA : 0 < A) {μ : ℝ} {f : Space 1 → ℝ}
    (hf : IsFirstNeumannEigenfunction (domain A) μ f) : μ = firstValueOne hA := by
  apply le_antisymm
  · exact hf.2.2 _ _ (firstValueOne_pos hA)
      ((oneWeight_eigen_iff hA).mp (convexSpectrum_neumann (oneWeight hA) (by decide)
        (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) 1))
  · exact convexSpectrum_first_le (oneWeight hA) (by decide) (domain_open A)
      (domain_bounded A) (domain_convex A) (domain_nonempty hA) hf.1
      ((oneWeight_eigen_iff hA).mpr hf.2.1)

theorem domain_closure {A : ℝ} (hA : 0 < A) :
    closure (domain A) = coordinate ⁻¹' Icc 0 A := by
  calc
    _ = coordinate ⁻¹' closure (Ioo 0 A) := (coordinate.toHomeomorph.preimage_closure _).symm
    _ = _ := by rw [closure_Ioo hA.ne]

theorem domain_frontier {A : ℝ} (hA : 0 < A) :
    frontier (domain A) = coordinate ⁻¹' ({0, A} : Set ℝ) := by
  calc
    _ = coordinate ⁻¹' frontier (Ioo 0 A) := (coordinate.toHomeomorph.preimage_frontier _).symm
    _ = _ := by rw [frontier_Ioo hA]

theorem source_first_cosine {A : ℝ} (hA : 0 < A) {μ : ℝ} {f : Space 1 → ℝ}
    (hf : IsFirstNeumannEigenfunction (domain A) μ f)
    (hcont : ContinuousOn f (closure (domain A))) :
    ∃ C : ℝ, C ≠ 0 ∧ ∀ t ∈ Icc 0 A, f (point t) = C * Real.cos (Real.pi * t / A) := by
  have hf' := (oneWeight_eigen_iff hA).mpr hf.2.1
  rw [source_first_value_eq hA hf] at hf'
  obtain ⟨u, hu, hrep⟩ := (isEigenfunction_iff (oneWeight hA)).mp hf'
  obtain ⟨F, C, hC, _hF, _hFae, hformula, hunique⟩ := first_eigenfunction_cosine_rep hA u hu
  have hg : ContinuousOn (f ∘ point) (Icc 0 A) := by
    apply hcont.comp point.continuous.continuousOn
    intro t ht
    simpa only [domain_closure hA, mem_preimage, coordinate_point] using ht
  have hgae : (f ∘ point) =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap (oneWeight hA) u ∘ point) :=
    ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq ((oneWeight hA).ae_iff.mp hrep)).symm
  have he := hunique (f ∘ point) hg hgae
  exact ⟨C, hC, fun t ht => (he ht).trans (hformula t ht)⟩

theorem source_first_frontier_pos {A : ℝ} (hA : 0 < A) {μ : ℝ} {f : Space 1 → ℝ}
    (hf : IsFirstNeumannEigenfunction (domain A) μ f)
    (hcont : ContinuousOn f (closure (domain A))) :
    ∃ x ∈ frontier (domain A), 0 < f x := by
  obtain ⟨C, hC, he⟩ := source_first_cosine hA hf hcont
  have h0 : f (point 0) = C := by simpa using he 0 ⟨le_rfl, hA.le⟩
  have h1 : f (point A) = -C := by
    simpa only [mul_div_cancel_right₀ Real.pi hA.ne', Real.cos_pi, mul_neg_one]
      using he A ⟨hA.le, le_rfl⟩
  rcases lt_or_gt_of_ne hC with hC | hC
  · exact ⟨point A, by simp [domain_frontier hA], by rw [h1]; exact neg_pos.mpr hC⟩
  · exact ⟨point 0, by simp [domain_frontier hA], by rwa [h0]⟩

end HotSpots.Interval

namespace HotSpots
theorem one_first_frontier_pos {D : Set (Space 1)} (hD : IsBoundedConvexDomain D)
    {μ : ℝ} {f : Space 1 → ℝ} (hf : IsFirstNeumannEigenfunction D μ f)
    (hcont : ContinuousOn f (closure D)) : 0 < maxOn (frontier D) f := by
  obtain ⟨a, b, hab, htrans⟩ := one_domain_translate_interval hD
  have hft := Translation.first_translate (RealLine.point a) hf
  have hct := Translation.continuousOn_closure (RealLine.point a) hcont
  rw [htrans] at hft hct
  obtain ⟨x, hx, hpos⟩ := Interval.source_first_frontier_pos (sub_pos.mpr hab) hft hct
  have hi := (Interval.domain_bounded (b - a)).isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hb := (hi.image_of_continuousOn (hct.mono frontier_subset_closure)).bddAbove
  have hp : 0 < maxOn (frontier (Interval.domain (b - a))) (fun x => f (x + RealLine.point a)) :=
    hpos.trans_le (le_csSup hb ⟨x, hx, rfl⟩)
  rw [← htrans, Translation.maxOn_frontier] at hp
  exact hp
end HotSpots
