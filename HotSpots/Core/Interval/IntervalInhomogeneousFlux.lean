import HotSpots.Core.Interval.IntervalMixedEquation

/-! The actual one-dimensional mixed weak equation with an arbitrary L2
source has a continuous flux and a C1 value. Positive sources give an
increasing value, without any time-dependent regularity assumption. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HotSpots.RealLine

theorem weakDerivative_inhomogeneous_flux {A : ℝ} {w f g z : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 A)) (hf : HasWeakDerivative (Ioo 0 A) f g)
    (hz : MemLp z 2 (volume.restrict (Ioo 0 A)))
    (heq : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 A →
      (∫ t in Ioo 0 A, w t * g t * deriv φ t) = ∫ t in Ioo 0 A, w t * z t * φ t) :
    HasWeakDerivative (Ioo 0 A) (fun t => w t * g t) (fun t => -(w t * z t)) := by
  have hwTop := continuous_memLp_top_interval hw
  refine ⟨hf.2.1.mul' hwTop, (hz.mul' hwTop).neg, ?_⟩
  intro φ hφ hc hs
  rw [heq φ hφ hc hs]
  simp only [neg_mul, integral_neg, neg_neg]

structure InhomogeneousFlux (A : ℝ) (w f g z : ℝ → ℝ) where
  value : ℝ → ℝ
  flux : ℝ → ℝ
  value_contDiff : ContDiffOn ℝ 1 value (Icc 0 A)
  flux_ac : AbsolutelyContinuousOnInterval flux 0 A
  value_ae : value =ᵐ[volume.restrict (Ioo 0 A)] f
  flux_ae : flux =ᵐ[volume.restrict (Ioo 0 A)] (fun t => w t * g t)
  value_derivative : ∀ t ∈ Icc 0 A, HasDerivWithinAt value (flux t / w t) (Icc 0 A) t
  flux_derivative : deriv flux =ᵐ[volume.restrict (Ioo 0 A)] (fun t => -(w t * z t))

theorem exists_inhomogeneousFlux {A : ℝ} (hA : 0 < A) {w f g z : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hf : HasWeakDerivative (Ioo 0 A) f g)
    (hz : MemLp z 2 (volume.restrict (Ioo 0 A)))
    (heq : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 A →
      (∫ t in Ioo 0 A, w t * g t * deriv φ t) = ∫ t in Ioo 0 A, w t * z t * φ t) :
    Nonempty (InhomogeneousFlux A w f g z) := by
  obtain ⟨F, hFac, hFae, hFd⟩ := exists_ac_representative hA hf
  obtain ⟨P, hPac, hPae, hPd⟩ := exists_ac_representative hA
    (weakDerivative_inhomogeneous_flux hw hf hz heq)
  have hPc : ContinuousOn P (Icc 0 A) := by
    simpa only [uIcc_of_le hA.le] using hPac.continuousOn
  have hdivc : ContinuousOn (fun t => P t / w t) (Icc 0 A) :=
    hPc.div hw (fun t ht => (hp t ht).ne')
  have hFg : deriv F =ᵐ[volume.restrict (Ioo 0 A)] (fun t => P t / w t) := by
    filter_upwards [hFd, hPae, ae_restrict_mem measurableSet_Ioo] with t ht hPt htI
    rw [ht.deriv, hPt]
    exact (mul_div_cancel_left₀ (g t) (hp t (Ioo_subset_Icc_self htI)).ne').symm
  exact ⟨⟨F, P, ac_contDiffOn_one_of_continuous hA hFac hdivc hFg, hPac, hFae, hPae,
    fun t ht => ac_hasDerivWithinAt_of_continuous hA hFac hdivc hFg ht,
    hPd.mono fun _ ht => ht.deriv⟩⟩

namespace InhomogeneousFlux
variable {A : ℝ} {w f g z : ℝ → ℝ} (c : InhomogeneousFlux A w f g z)

theorem green_identity (hA : 0 < A) {v h V : ℝ → ℝ}
    (hV : AbsolutelyContinuousOnInterval V 0 A)
    (hv : V =ᵐ[volume.restrict (Ioo 0 A)] v)
    (hd : deriv V =ᵐ[volume.restrict (Ioo 0 A)] h) :
    (∫ t in Ioo 0 A, w t * g t * h t) - (∫ t in Ioo 0 A, w t * z t * v t) =
      c.flux A * V A - c.flux 0 * V 0 := by
  have hi := c.flux_ac.integral_mul_deriv_eq_deriv_mul hV
  rw [intervalIntegral_eq_setIntegral hA.le, intervalIntegral_eq_setIntegral hA.le] at hi
  have hleft : (∫ t in Ioo 0 A, c.flux t * deriv V t) = ∫ t in Ioo 0 A, w t * g t * h t := by
    apply integral_congr_ae
    filter_upwards [c.flux_ae, hd] with t ht hdt
    rw [ht, hdt]
  have hright : (∫ t in Ioo 0 A, deriv c.flux t * V t) =
      -(∫ t in Ioo 0 A, w t * z t * v t) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [c.flux_derivative, hv] with t ht hvt
    rw [ht, hvt, neg_mul]
  rw [hleft, hright] at hi
  linarith

theorem right_flux_zero (hA : 0 < A)
    (hlinear : (∫ t in Ioo 0 A, w t * g t) = ∫ t in Ioo 0 A, w t * z t * t) :
    c.flux A = 0 := by
  have hi := c.green_identity hA
    (v := fun t => t) (h := fun _ => 1) (V := fun t => t)
    contDiff_id.contDiffOn.absolutelyContinuousOnInterval EventuallyEq.rfl
    (Eventually.of_forall fun t => deriv_id t)
  simp only [mul_one, mul_zero, sub_zero, hlinear, sub_self] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right hA.ne'

theorem flux_nonnegative (hA : 0 < A) (hw : ∀ t ∈ Icc 0 A, 0 < w t)
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 A), 0 ≤ z t) (hEnd : c.flux A = 0)
    {x : ℝ} (hx : x ∈ Icc 0 A) : 0 ≤ c.flux x := by
  have hi := ac_sub_eq_integral hA.le c.flux_ac c.flux_derivative hx ⟨hA.le, le_rfl⟩ hx.2
  have hn : (∫ t in Ioo x A, -(w t * z t)) ≤ 0 := by
    apply integral_nonpos_of_ae
    have hz' := hz.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (Ioo_subset_Ioo hx.1 le_rfl)))
    filter_upwards [hz', ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact neg_nonpos.mpr (mul_nonneg (hw t ⟨hx.1.trans htI.1.le, htI.2.le⟩).le ht)
  rw [hEnd] at hi
  linarith

theorem monotone (hA : 0 < A) (hw : ∀ t ∈ Icc 0 A, 0 < w t)
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 A), 0 ≤ z t) (hEnd : c.flux A = 0) :
    MonotoneOn c.value (Icc 0 A) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 A) c.value_contDiff.continuousOn
  · intro x hx
    exact (c.value_derivative x (interior_subset hx)).differentiableWithinAt.mono interior_subset
  · intro x hx
    have hx' : x ∈ Ioo 0 A := by simpa only [interior_Icc] using hx
    rw [((c.value_derivative x (Ioo_subset_Icc_self hx')).hasDerivAt
      (Icc_mem_nhds hx'.1 hx'.2)).deriv]
    exact div_nonneg (c.flux_nonnegative hA hw hz hEnd (Ioo_subset_Icc_self hx'))
      (hw x (Ioo_subset_Icc_self hx')).le

end InhomogeneousFlux
end HotSpots.RealLine
