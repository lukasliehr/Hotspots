import HotSpots.Sobolev.Interval.RealWeakDerivative

/-! Absolutely continuous representatives for actual one-dimensional weak pairs.
The primitive construction and its converse retain every smooth compact test.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem restrict_open_closed (a b : ℝ) :
    volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

theorem continuous_memLp_interval {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioo a b)) := by
  rw [restrict_open_closed]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

theorem intervalIntegral_eq_setIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, f t) = ∫ t in Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]

theorem weakDerivative_of_ac {A : ℝ} (hA : 0 ≤ A) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 A)
    (hf₂ : MemLp f 2 (volume.restrict (Ioo 0 A)))
    (hg₂ : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g) :
    HasWeakDerivative (Ioo 0 A) f g := by
  refine ⟨hf₂, hg₂, ?_⟩
  intro φ hφ hc hs
  have hφac : AbsolutelyContinuousOnInterval φ 0 A :=
    (hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.absolutelyContinuousOnInterval
  have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => (hs hx).1.false)
  have hEnd : φ A = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => (hs hx).2.false)
  have hi := hf.integral_mul_deriv_eq_deriv_mul hφac
  rw [intervalIntegral_eq_setIntegral hA, intervalIntegral_eq_setIntegral hA, h0, hEnd] at hi
  simp only [mul_zero, sub_self, zero_sub] at hi
  rw [hi]
  congr 1
  exact integral_congr_ae (hd.mul EventuallyEq.rfl)

theorem weakDerivative_of_ac_deriv {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 A)
    (hf₂ : MemLp f 2 (volume.restrict (Ioo 0 A)))
    (hd₂ : MemLp (deriv f) 2 (volume.restrict (Ioo 0 A))) :
    HasWeakDerivative (Ioo 0 A) f (deriv f) :=
  weakDerivative_of_ac hA hf hf₂ hd₂ EventuallyEq.rfl

theorem memLp_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hg.integrable (by norm_num))

theorem exists_ac_representative {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (h : HasWeakDerivative (Ioo 0 A) f g) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 A ∧
      F =ᵐ[volume.restrict (Ioo 0 A)] f ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 A), HasDerivAt F (g t) t) := by
  let P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hg := memLp_intervalIntegrable hA.le h.2.1
  have hPac : AbsolutelyContinuousOnInterval P 0 A :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hPd : ∀ᵐ t ∂volume.restrict (Ioo 0 A), HasDerivAt P (g t) t := by
    filter_upwards [ae_restrict_of_ae hg.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact ht (by simpa only [uIcc_of_le hA.le] using Ioo_subset_Icc_self htI) 0 (by simp)
  have hP₂ := continuous_memLp_interval
    (by simpa only [uIcc_of_le hA.le] using hPac.continuousOn)
  have hPw := weakDerivative_of_ac hA.le hPac hP₂ h.2.1 (hPd.mono fun _ ht => ht.deriv)
  have hz : HasWeakDerivative (Ioo 0 A) (f - P) (fun _ => 0) := by
    have hh := h.sub hPw
    have heq : g - g = (fun _ : ℝ => 0) := by funext x; simp
    rw [heq] at hh
    exact hh
  obtain ⟨c, hc⟩ := hz.eq_const_of_zero isOpen_Ioo (convex_Ioo 0 A).isPreconnected
  refine ⟨fun x => c + P x, ?_, ?_, ?_⟩
  · have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 A :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval
    exact hconst.fun_add hPac
  · filter_upwards [hc] with x hx
    dsimp only [Pi.sub_apply] at hx
    linarith
  · exact hPd.mono fun x hx => hx.const_add c

theorem continuous_representative_unique {A : ℝ} (hA : 0 < A) {F H : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 A)) (hH : ContinuousOn H (Icc 0 A))
    (heq : F =ᵐ[volume.restrict (Ioo 0 A)] H) : EqOn F H (Icc 0 A) := by
  rw [restrict_open_closed] at heq
  exact Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hA) heq hF hH

end HotSpots.RealLine
