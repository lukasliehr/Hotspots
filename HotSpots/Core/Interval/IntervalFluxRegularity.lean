import HotSpots.Core.Interval.IntervalClassical

/-! The local weak-to-classical step for interval eigenfunctions. The weighted
flux has a weak derivative; its actual representative upgrades the scalar
representative to C². Boundary conditions are a separate step.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem continuous_memLp_top_interval {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f (⊤ : ENNReal) (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

theorem weakDerivative_flux {A μ : ℝ} {w f g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 A)) (hf : HasWeakDerivative (Ioo 0 A) f g)
    (heq : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 A →
      (∫ t in Ioo 0 A, w t * g t * deriv φ t) = μ * ∫ t in Ioo 0 A, w t * f t * φ t) :
    HasWeakDerivative (Ioo 0 A) (fun t => w t * g t) (fun t => -μ * (w t * f t)) := by
  have hwTop := continuous_memLp_top_interval hw
  refine ⟨hf.2.1.mul' hwTop, (hf.1.mul' hwTop).const_mul (-μ), ?_⟩
  intro φ hφ hc hs
  rw [heq φ hφ hc hs]
  simp_rw [mul_assoc (-μ), integral_const_mul]
  ring

structure ClassicalFlux (A μ : ℝ) (w f g : ℝ → ℝ) where
  value : ℝ → ℝ
  flux : ℝ → ℝ
  value_contDiff : ContDiffOn ℝ 2 value (Icc 0 A)
  flux_contDiff : ContDiffOn ℝ 1 flux (Icc 0 A)
  value_ae : value =ᵐ[volume.restrict (Ioo 0 A)] f
  flux_ae : flux =ᵐ[volume.restrict (Ioo 0 A)] (fun t => w t * g t)
  value_derivative : ∀ t ∈ Icc 0 A, HasDerivWithinAt value (flux t / w t) (Icc 0 A) t
  flux_derivative : ∀ t ∈ Icc 0 A, HasDerivWithinAt flux (-μ * (w t * value t)) (Icc 0 A) t

theorem exists_classicalFlux {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hf : HasWeakDerivative (Ioo 0 A) f g)
    (heq : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 A →
      (∫ t in Ioo 0 A, w t * g t * deriv φ t) = μ * ∫ t in Ioo 0 A, w t * f t * φ t) :
    Nonempty (ClassicalFlux A μ w f g) := by
  obtain ⟨F, hFac, hFae, hFd⟩ := exists_ac_representative hA hf
  obtain ⟨P, hPac, hPae, hPd⟩ := exists_ac_representative hA
    (weakDerivative_flux hw.continuousOn hf heq)
  have hFc : ContinuousOn F (Icc 0 A) := by
    simpa only [uIcc_of_le hA.le] using hFac.continuousOn
  have hPc : ContinuousOn P (Icc 0 A) := by
    simpa only [uIcc_of_le hA.le] using hPac.continuousOn
  have hdivc : ContinuousOn (fun t => P t / w t) (Icc 0 A) :=
    hPc.div hw.continuousOn (fun t ht => (hp t ht).ne')
  have hFg : deriv F =ᵐ[volume.restrict (Ioo 0 A)] (fun t => P t / w t) := by
    filter_upwards [hFd, hPae, ae_restrict_mem measurableSet_Ioo] with t ht hPt htI
    rw [ht.deriv, hPt]
    exact (mul_div_cancel_left₀ (g t) (hp t (Ioo_subset_Icc_self htI)).ne').symm
  have hFP : ∀ t ∈ Icc 0 A, HasDerivWithinAt F (P t / w t) (Icc 0 A) t :=
    fun t ht => ac_hasDerivWithinAt_of_continuous hA hFac hdivc hFg ht
  have hPg : deriv P =ᵐ[volume.restrict (Ioo 0 A)] (fun t => -μ * (w t * F t)) := by
    filter_upwards [hPd, hFae] with t ht hFt
    rw [ht.deriv, hFt]
  have hPc' : ContDiffOn ℝ 1 P (Icc 0 A) :=
    ac_contDiffOn_one_of_continuous hA hPac (continuousOn_const.mul (hw.continuousOn.mul hFc)) hPg
  have hdiv : ContDiffOn ℝ 1 (fun t => P t / w t) (Icc 0 A) :=
    hPc'.div hw (fun t ht => (hp t ht).ne')
  exact ⟨⟨F, P, contDiffOn_succ_of_derivative hA hdiv hFP, hPc', hFae, hPae, hFP,
    fun t ht => ac_hasDerivWithinAt_of_continuous hA hPac
      (continuousOn_const.mul (hw.continuousOn.mul hFc)) hPg ht⟩⟩

end HotSpots.RealLine
