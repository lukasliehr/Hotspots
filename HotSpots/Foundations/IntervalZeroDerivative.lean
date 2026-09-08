import HotSpots.Foundations.IntervalTestPrimitive

/-! A locally integrable distribution with zero derivative on an open
interval is constant a.e. All products use compact tests inside the interval. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem locallyIntegrable_mul_test {I : Set ℝ} {h f : ℝ → ℝ}
    (hh : LocallyIntegrableOn h I volume) (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ I) : Integrable (fun x => h x * f x) := by
  have hi := (hh.integrableOn_compact_subset hs hc).mul_continuousOn hf.continuousOn hc
  exact (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right _ _).trans (subset_tsupport f))).mp hi

theorem interval_unit_test {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ I ∧ ∫ x, χ x = 1 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.mp ho x hx
  let b : ContDiffBump x := {
    rIn := R / 4
    rOut := R / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact (closedBall_subset_ball (by dsimp only [b]; linarith : b.rOut < R)).trans hb

theorem locallyIntegrable_eq_const_of_zero_derivative {I : Set ℝ} (ho : IsOpen I) (hI : Convex ℝ I)
    {h : ℝ → ℝ} (hh : LocallyIntegrableOn h I volume)
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
      ∫ x in I, h x * deriv ψ x = 0) :
    ∃ c : ℝ, h =ᵐ[volume.restrict I] (fun _ => c) := by
  by_cases hn : I.Nonempty
  · obtain ⟨χ, hχ, hcχ, hsχ, hiχ⟩ := interval_unit_test ho hn
    let c := ∫ x, h x * χ x
    have hχi := locallyIntegrable_mul_test hh hχ.continuous hcχ hsχ
    have htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
        ∫ x, h x * η x = c * ∫ x, η x := by
      intro η hη hcη hsη
      let m := ∫ x, η x
      let ζ := fun x => η x - m * χ x
      have hζ : ContDiff ℝ ∞ ζ := hη.sub (contDiff_const.mul hχ)
      have hcζ : HasCompactSupport ζ := hcη.sub hcχ.mul_left
      have hsζ : tsupport ζ ⊆ I := (tsupport_sub η (fun x => m * χ x)).trans
        (union_subset hsη (tsupport_mul_subset_right.trans hsχ))
      have hzζ : ∫ x, ζ x = 0 := by
        rw [integral_sub (hη.continuous.integrable_of_hasCompactSupport hcη)
          ((hχ.continuous.integrable_of_hasCompactSupport hcχ).const_mul m), integral_const_mul, hiχ]
        dsimp only [m]
        ring
      obtain ⟨P, hP, hcP, hsP, hdP⟩ := compact_zero_test_primitive hI hζ hcζ hsζ hzζ
      have hz := hw P hP hcP hsP
      rw [hdP] at hz
      have he : (∫ x in I, h x * ζ x) = ∫ x, h x * ζ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hsζ ht)), mul_zero]
      have hηi := locallyIntegrable_mul_test hh hη.continuous hcη hsη
      have he' : (∫ x, h x * ζ x) = (∫ x, h x * η x) - m * c := by
        calc
          _ = ∫ x, h x * η x - m * (h x * χ x) := by
            congr 1
            funext x
            dsimp only [ζ]
            ring
          _ = _ := by rw [integral_sub hηi (hχi.const_mul m), integral_const_mul]
      rw [he, he'] at hz
      dsimp only [m] at hz
      nlinarith only [hz]
    have hloc : LocallyIntegrableOn (fun x => h x - c) I volume :=
      hh.sub ((show LocallyIntegrable (fun _ : ℝ => c) volume from
        continuous_const.locallyIntegrable).locallyIntegrableOn I)
    have hae := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro η hη hcη hsη
      have hi := locallyIntegrable_mul_test hh hη.continuous hcη hsη
      have hiη : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hcη
      calc
        (∫ x, η x • (h x - c)) = ∫ x, h x * η x - c * η x := by
          congr 1
          funext x
          simp only [smul_eq_mul]
          ring
        _ = 0 := by
          rw [integral_sub hi (hiη.const_mul c), integral_const_mul, htest η hη hcη hsη, sub_self])
    refine ⟨c, ?_⟩
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem ho.measurableSet] with x hx hxI
    exact sub_eq_zero.mp (hx hxI)
  · have he : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    exact ⟨0, by simp [he, Filter.EventuallyEq]⟩

end HotSpots.RealLine
