import HotSpots.Wings.SpectralLimit.CoreRayleighEquality
import HotSpots.Wings.SpectralLimit.WeightedProbabilityEigen

/-! Probability norm and a strict sign on a set of positive measure fix a simple real eigenspace uniquely. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem equal_norm_eigen_eq_or_neg (J : V →L[ℝ] H) {μ : ℝ} {u v : V}
    (hdim : Module.finrank ℝ (formEigenspace J μ) = 1)
    (hu : IsEigenfunction J μ u) (hv : IsEigenfunction J μ v)
    (hn : ‖J v‖ = ‖J u‖) : v = u ∨ v = -u := by
  let u' : formEigenspace J μ := ⟨u, (mem_formEigenspace J μ u).mpr hu.2⟩
  let v' : formEigenspace J μ := ⟨v, (mem_formEigenspace J μ v).mpr hv.2⟩
  have hu' : u' ≠ 0 := by
    intro h
    have hz : u = 0 := congrArg Subtype.val h
    exact hu.1 (by rw [hz, map_zero])
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hu' v'
  have heq : c • u = v := congrArg Subtype.val hc
  have hnorm := congrArg (fun x => ‖J x‖) heq
  rw [map_smul, norm_smul, hn] at hnorm
  have habs : |c| = 1 := (mul_right_cancel₀ (norm_ne_zero_iff.mpr hu.1))
    (by simpa only [Real.norm_eq_abs, one_mul] using hnorm)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with hc1 | hcn
  · exact Or.inl (by simpa only [hc1, one_smul] using heq.symm)
  · exact Or.inr (by simpa only [hcn, neg_one_smul] using heq.symm)

end HotSpots.Variational

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {U : Set (Space d)} (W : Weight U) [IsFiniteMeasure (volume.restrict U)]
  (hU : volume.restrict U ≠ 0)

theorem probability_oriented_eigen_unique {μ : ℝ} {u v : graph W}
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap W) μ) = 1)
    (hu : IsFormEigenfunction W μ u) (hv : IsFormEigenfunction W μ v)
    (hunitU : (∫ z, scalarMap W u z ^ 2 ∂(W.normalize hU).measure) = 1)
    (hunitV : (∫ z, scalarMap W v z ^ 2 ∂(W.normalize hU).measure) = 1)
    {P : Set (Space d)} (hPU : P ⊆ U) (hP : volume.restrict P ≠ 0)
    (hposU : ∀ᵐ z ∂volume.restrict P, 0 < scalarMap W u z)
    (hposV : ∀ᵐ z ∂volume.restrict P, 0 < scalarMap W v z) : v = u := by
  have hmass : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hU) W.mass_lt_top.ne
  rw [probability_scalar_square] at hunitU hunitV
  have hsq : ‖scalarMap W v‖ ^ 2 = ‖scalarMap W u‖ ^ 2 := by
    have h1 := (div_eq_iff hmass.ne').mp hunitU
    have h2 := (div_eq_iff hmass.ne').mp hunitV
    exact h2.trans h1.symm
  have hnorm : ‖scalarMap W v‖ = ‖scalarMap W u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rcases Variational.equal_norm_eigen_eq_or_neg (scalarMap W) hdim hu hv hnorm with h | h
  · exact h
  · have hs : scalarMap W v =ᵐ[volume.restrict U] (fun z => -scalarMap W u z) := by
      apply W.ae_iff.mp
      rw [h, map_neg]
      exact Lp.coeFn_neg _
    let : NeZero (volume.restrict P) := ⟨hP⟩
    obtain ⟨z, hz, hp, hq⟩ := ((ae_restrict_of_ae_restrict_of_subset hPU hs).and (hposU.and hposV)).exists
    linarith

end HotSpots.WeightedSobolev
