import HotSpots.Core.ProductMixing.GaussianBallOUMixing
import HotSpots.Core.ProductMixing.NeumannHeatEigen
import HotSpots.Core.SpectralGap.WeightedGraphMean
import HotSpots.Heat.Ultracontractivity.ClosureEssentialNorm

/-! The sharp lower bound two for every nonconstant eigenvalue of the
Gaussian-ball Neumann form, obtained from the actual OU heat mixing rate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.GaussianBall

open WeightedSobolev

private theorem decay_rate_ge_two {β C : ℝ} (_hC : 0 ≤ C)
    (hdecay : ∀ t : ℝ≥0, 1 ≤ t →
      Real.exp (-β * (t : ℝ)) ≤ C * Real.exp (-2 * (t : ℝ))) :
    2 ≤ β := by
  by_contra hβ
  have hc : 0 < 2 - β := sub_pos.mpr (lt_of_not_ge hβ)
  have hshift : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun m : ℕ => (2 - β) * ((m : ℝ) + 1)) atTop atTop :=
    hshift.const_mul_atTop hc
  have hexp : Tendsto (fun m : ℕ => Real.exp ((2 - β) * ((m : ℝ) + 1))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  obtain ⟨m, hm⟩ := (hexp.eventually (eventually_gt_atTop C)).exists
  let t : ℝ≥0 := ⟨m + 1, by positivity⟩
  have ht : 1 ≤ t := by
    change (1 : ℝ) ≤ (m : ℝ) + 1
    norm_num
  have hbound : Real.exp ((2 - β) * ((m : ℝ) + 1)) ≤ C := by
    calc
      Real.exp ((2 - β) * ((m : ℝ) + 1)) =
          Real.exp (-β * (t : ℝ)) / Real.exp (-2 * (t : ℝ)) := by
        rw [← Real.exp_sub]
        congr 2
        change (2 - β) * ((m : ℝ) + 1) =
          -β * ((m : ℝ) + 1) - -2 * ((m : ℝ) + 1)
        ring
      _ ≤ C := (div_le_iff₀ (Real.exp_pos _)).2 (hdecay t ht)
  exact (not_lt_of_ge hbound) hm

theorem transverse_firstValue_ge_two (k : ℕ) :
    2 ≤ Variational.formValue
      (scalarMap (ouWeight (n := k + 1) (by omega)))
      (convexSpectrum (ouWeight (n := k + 1) (by omega)) (by omega)
        (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1))
        (ouDomain_convex (k + 1)) (ouDomain_nonempty (by omega))) 1 := by
  let n : ℕ := k + 1
  have hn : 0 < n := by simp [n]
  let D : Set (Space n) := ouDomain n
  let W : Weight D := ouWeight hn
  have ho : IsOpen D := ouDomain_open n
  have hb : Bornology.IsBounded D := ouDomain_bounded n
  have hc : Convex ℝ D := ouDomain_convex n
  have hne : D.Nonempty := ouDomain_nonempty hn
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  letI : IsProbabilityMeasure W.measure := by
    dsimp only [W, D, ouWeight, ouDomain]
    infer_instance
  let s := convexSpectrum W hn ho hb hc hne
  let β := Variational.formValue (scalarMap W) s 1
  let u := Variational.formVector (scalarMap W) s 1
  let f := scalarMap W u
  change 2 ≤ β
  have hβ : 0 < β := convexSpectrum_first_positive W hn ho hb hc hne
  have hu : IsFormEigenfunction W β u :=
    Variational.formVector_eigen (scalarMap W) s 1
  have hf_basis : f = s.basis 1 := Variational.formVector_scalar (scalarMap W) s 1
  have hf_ne : f ≠ 0 := by
    rw [hf_basis]
    exact s.basis.orthonormal.ne_zero 1
  have hmean : (∫ x, f x ∂W.measure) = 0 := by
    rw [← meanMap_probability W u]
    exact form_eigen_mean_zero W hβ.ne' hu
  let R : ℝ := radius n
  have hR : 0 < R := by simpa [R] using radius_pos hn
  let U : Space n → ℝ := potential n R
  have hU : ContDiff ℝ ∞ U := potential_smooth n R
  have hUc : ConvexOn ℝ D U := potential_convex n R D hc
  obtain ⟨L, hLcl⟩ : ∃ L : ℝ≥0, LipschitzOnWith L U (closure D) :=
    hU.contDiffOn.exists_lipschitzOnWith (by simp) hc.closure hb.isCompact_closure
  have hL : LipschitzOnWith L U D := hLcl.mono subset_closure
  have hdensity : ∀ᵐ x ∂volume.restrict D,
      (W.density x : ℝ) = Real.exp (-U x) := by
    apply Eventually.of_forall
    intro x
    exact potential_density n hn hR x
  have hclosure := (actual_neumann_eigen_gradient W hn ho hb hc hne
    hL hUc hdensity hβ hu).1
  obtain ⟨H, hHLip, _hHbound, hHrep⟩ := hclosure
  let M : ℝ := (eLpNorm f (⊤ : ENNReal) W.measure).toReal
  have hess := continuous_closure_essential_norm W ho hb hne f
    hHLip.continuousOn hHrep
  have hMpos : 0 < M := by
    apply ENNReal.toReal_pos
    · intro hz
      have hae : f =ᵐ[W.measure] 0 :=
        (MeasureTheory.eLpNorm_eq_zero_iff (Lp.aestronglyMeasurable f)
          (by simp : (⊤ : ENNReal) ≠ 0)).mp hz
      apply hf_ne
      apply Lp.ext
      exact hae.trans (Lp.coeFn_zero ℝ 2 W.measure).symm
    · exact hess.1.2.ne
  obtain ⟨x, hx, hxmax⟩ := DomainBasics.maxOn_attained hb.isCompact_closure
    (hne.mono subset_closure) hHLip.continuousOn.norm
  have hxM : ‖H x‖ = M := hxmax.trans hess.2
  let Hc : C(closure D, ℝ) := closureOfRepresentative H hHLip.continuousOn
  have hHinput : closureInput W ho hb Hc = f :=
    closureOfRepresentative_input W ho hb hHLip.continuousOn f hHrep
  let C : ℝ := 2 * Real.sqrt 2 * Real.exp 2 * Real.sqrt (n : ℝ)
  have hC : 0 ≤ C := by positivity
  apply decay_rate_ge_two hC
  intro t ht
  obtain ⟨F, hFinput, hFbound⟩ := actual_transverse_ou_mixing k t ht f hess.1
  have hheat : neumannHeat W hn ho hb hc hne t f =
      Spectral.heatFactor β t • f :=
    neumannHeat_formEigenfunction W hn ho hb hc hne t hu
  have hscaled : closureInput W ho hb (Spectral.heatFactor β t • Hc) =
      Spectral.heatFactor β t • f := by
    rw [map_smul, hHinput]
  have hFeq : F = Spectral.heatFactor β t • Hc := by
    apply closureInput_injective W ho hb
    exact hFinput.trans (hheat.trans hscaled.symm)
  have hpoint := hFbound ⟨x, hx⟩
  rw [hmean, sub_zero, hFeq] at hpoint
  change ‖Spectral.heatFactor β t * H x‖ ≤ _ at hpoint
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_pos (Spectral.heatFactor_pos β t), hxM] at hpoint
  have hpoint' : Spectral.heatFactor β t * M ≤
      (C * Real.exp (-2 * (t : ℝ))) * M := by
    simpa only [C, n, Nat.cast_add, Nat.cast_one, mul_assoc] using hpoint
  have hcancel : Spectral.heatFactor β t ≤ C * Real.exp (-2 * (t : ℝ)) := by
    exact (mul_le_mul_iff_of_pos_right hMpos).mp hpoint'
  simpa only [Spectral.heatFactor, C, n, Nat.cast_add, Nat.cast_one] using hcancel

theorem transverseValue_ge_two {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 0 < j) :
    2 ≤ Variational.formValue (scalarMap (ouWeight hn))
      (convexSpectrum (ouWeight hn) hn (ouDomain_open n) (ouDomain_bounded n)
        (ouDomain_convex n) (ouDomain_nonempty hn)) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (transverse_firstValue_ge_two k).trans
    (Variational.formValue_monotone _ _ (by omega : 1 ≤ j))

end HotSpots.GaussianBall
