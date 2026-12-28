import HotSpots.Wings.Transport.WeakTransport
import HotSpots.Sobolev.Approximation.InteriorLipschitzMollifier

/-!
# Transport commutator and weak first integrals

The quantitative estimate translates the almost-everywhere transport identity
before integrating it against a compact probability kernel.  The curve theorem
then mollifies on a uniform neighborhood of the compact characteristic image
and sends the kernel radius to zero.  At no point is an almost-everywhere
identity restricted to the characteristic itself.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.WeakTransport

variable {d : ℕ} {O : Set (Space d)} {a : Space d → Space d}
  {F : Space d → ℝ} {La LF : ℝ≥0} {δ : ℝ}

theorem mem_kernelInterior_of_closedBall {x : Space d} {b δ : ℝ}
    (hb : 0 < b) (hδ : δ < b) (hball : closedBall x b ⊆ O) :
    x ∈ LipschitzAnalysis.kernelInterior O δ := by
  rw [LipschitzAnalysis.mem_kernelInterior_iff]
  apply (ENNReal.ofReal_lt_ofReal_iff hb).mpr hδ |>.trans_le
  rw [Metric.le_infEDist]
  intro y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  by_contra hn
  have hyO : y ∈ O := hball (by simpa only [mem_closedBall, dist_comm] using le_of_not_ge hn)
  exact hy hyO

theorem transport_commutator_bound
    (ho : IsOpen O) (ha : LipschitzOnWith La a O)
    (hF : LipschitzOnWith LF F O)
    (htransport : ∀ᵐ y ∂volume.restrict O,
      inner ℝ (a y) (gradient F y) = 0)
    (k : Mollification.ProbabilityKernel d)
    (hksmooth : ContDiff ℝ ∞ k) (hkcompact : HasCompactSupport k)
    (hδ : 0 ≤ δ) (hksupport : tsupport k ⊆ closedBall (0 : Space d) δ)
    {x : Space d} (hx : x ∈ LipschitzAnalysis.kernelInterior O δ) :
    |inner ℝ (a x) (gradient (LipschitzAnalysis.regularize k F) x)| ≤
      (La : ℝ) * (LF : ℝ) * δ := by
  have hxO : x ∈ O := LipschitzAnalysis.kernelInterior_subset hδ hx
  have hsub : ∀ᵐ h ∂k.measure, x - h ∈ O := by
    filter_upwards [k.ae_norm_le hksupport] with h hh
    apply LipschitzAnalysis.kernelInterior_buffer hx
    simpa only [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hh
  have htransport' : ∀ᵐ y ∂volume, y ∈ O →
      inner ℝ (a y) (gradient F y) = 0 :=
    (ae_restrict_iff' ho.measurableSet).mp htransport
  have htranslated : ∀ᵐ h ∂volume, x - h ∈ O →
      inner ℝ (a (x - h)) (gradient F (x - h)) = 0 :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae htransport'
  have hac : k.measure ≪ volume := withDensity_absolutelyContinuous _ _
  have hzero : ∀ᵐ h ∂k.measure,
      inner ℝ (a (x - h)) (gradient F (x - h)) = 0 := by
    filter_upwards [hac.ae_le htranslated, hsub] with h ht hm
    exact ht hm
  have hgrad : ∀ᵐ h ∂k.measure, ‖gradient F (x - h)‖ ≤ (LF : ℝ) := by
    filter_upwards [hsub] with h hh
    exact LipschitzAnalysis.norm_gradient_le_on ho hF hh
  have hgrad_int : Integrable (fun h => gradient F (x - h)) k.measure :=
    (memLp_top_of_bound
      ((LipschitzAnalysis.measurable_gradient F).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
      (LF : ℝ) hgrad).integrable le_top
  rw [LipschitzAnalysis.regularize_gradient_on ho hF hksmooth hkcompact hksupport hx,
    ← k.integral_measure]
  rw [← integral_inner hgrad_int (a x)]
  have heq : (∫ h, inner ℝ (a x) (gradient F (x - h)) ∂k.measure) =
      ∫ h, inner ℝ (a x - a (x - h)) (gradient F (x - h)) ∂k.measure := by
    apply integral_congr_ae
    filter_upwards [hzero] with h hz
    rw [inner_sub_left, hz, sub_zero]
  rw [heq]
  have hbound : ∀ᵐ h ∂k.measure,
      ‖inner ℝ (a x - a (x - h)) (gradient F (x - h))‖ ≤
        (La : ℝ) * (LF : ℝ) * δ := by
    filter_upwards [hsub, k.ae_norm_le hksupport, hgrad] with h hhO hhn hhg
    calc
      ‖inner ℝ (a x - a (x - h)) (gradient F (x - h))‖
          ≤ ‖a x - a (x - h)‖ * ‖gradient F (x - h)‖ := norm_inner_le_norm _ _
      _ ≤ ((La : ℝ) * ‖x - (x - h)‖) * (LF : ℝ) :=
        mul_le_mul (ha.norm_sub_le hxO hhO) hhg (norm_nonneg _) (by positivity)
      _ = (La : ℝ) * (LF : ℝ) * ‖h‖ := by
        rw [show x - (x - h) = h by abel]
        ring
      _ ≤ (La : ℝ) * (LF : ℝ) * δ :=
        mul_le_mul_of_nonneg_left hhn (mul_nonneg La.coe_nonneg LF.coe_nonneg)
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ,
    one_smul] using
    norm_integral_le_of_norm_le (μ := k.measure)
      (integrable_const ((La : ℝ) * (LF : ℝ) * δ)) hbound

/-- A Lipschitz weak first integral is constant on every compact interior
`C¹` characteristic segment. -/
theorem constant_on_integral_curve
    (ho : IsOpen O) (ha : LipschitzOnWith La a O)
    (hF : LipschitzOnWith LF F O)
    (htransport : ∀ᵐ y ∂volume.restrict O,
      inner ℝ (a y) (gradient F y) = 0)
    {u v : ℝ} (huv : u ≤ v) {ξ : ℝ → Space d}
    (hξcont : ContinuousOn ξ (Icc u v))
    (hξderiv : ∀ t ∈ Icc u v,
      HasDerivWithinAt ξ (a (ξ t)) (Icc u v) t)
    (hξO : MapsTo ξ (Icc u v) O) :
    F (ξ v) = F (ξ u) := by
  have hK : IsCompact (ξ '' Icc u v) := isCompact_Icc.image_of_continuousOn hξcont
  have hKO : ξ '' Icc u v ⊆ O := image_subset_iff.mpr hξO
  obtain ⟨b, hb, hbO⟩ := hK.exists_cthickening_subset_open ho hKO
  have hbuffer (t : ℝ) (ht : t ∈ Icc u v) : closedBall (ξ t) b ⊆ O :=
    (closedBall_subset_cthickening (mem_image_of_mem ξ ht) b).trans hbO
  let r : ℕ → ℝ := fun n => (Mollification.bump d n).rOut
  let k : ℕ → Mollification.ProbabilityKernel d := fun n =>
    Mollification.ProbabilityKernel.ofBump (Mollification.bump d n)
  have hr : Tendsto r atTop (𝓝 0) := Mollification.bump_rOut_tendsto d
  have hrb : ∀ᶠ n : ℕ in atTop, r n < b := hr.eventually (gt_mem_nhds hb)
  have hevent : ∀ᶠ n : ℕ in atTop,
      ‖F (ξ v) - F (ξ u)‖ ≤
        (2 * (LF : ℝ) + (v - u) * (La : ℝ) * (LF : ℝ)) * r n := by
    filter_upwards [hrb] with n hn
    have hrpos : 0 < r n := (Mollification.bump d n).rOut_pos
    have hsup : tsupport (k n) ⊆ closedBall (0 : Space d) (r n) := by
      change tsupport (Mollification.ProbabilityKernel.ofBump (Mollification.bump d n)) ⊆
        closedBall (0 : Space d) (Mollification.bump d n).rOut
      rw [Mollification.ProbabilityKernel.ofBump_tsupport]
    have hksmooth : ContDiff ℝ ∞ (k n) := (Mollification.bump d n).contDiff_normed
    have hkcompact : HasCompactSupport (k n) :=
      (Mollification.bump d n).hasCompactSupport_normed
    have hxin (t : ℝ) (ht : t ∈ Icc u v) :
        ξ t ∈ LipschitzAnalysis.kernelInterior O (r n) :=
      mem_kernelInterior_of_closedBall hb hn (hbuffer t ht)
    have hsmooth : ContDiffOn ℝ ∞ (LipschitzAnalysis.regularize (k n) F)
        (LipschitzAnalysis.kernelInterior O (r n)) :=
      LipschitzAnalysis.regularize_contDiffOn hF
        hksmooth hkcompact hsup
    have hcurveDeriv (t : ℝ) (ht : t ∈ Icc u v) :
        HasDerivWithinAt
          (LipschitzAnalysis.regularize (k n) F ∘ ξ)
          ((fderiv ℝ (LipschitzAnalysis.regularize (k n) F) (ξ t)) (a (ξ t)))
          (Icc u v) t := by
      have hdiffWithin := hsmooth.differentiableOn (by simp) (ξ t) (hxin t ht)
      have hdiff : DifferentiableAt ℝ (LipschitzAnalysis.regularize (k n) F) (ξ t) :=
        hdiffWithin.differentiableAt
          ((LipschitzAnalysis.kernelInterior_open O (r n)).mem_nhds (hxin t ht))
      exact hdiff.hasFDerivAt.comp_hasDerivWithinAt t (hξderiv t ht)
    have hderivBound (t : ℝ) (ht : t ∈ Icc u v) :
        ‖(fderiv ℝ (LipschitzAnalysis.regularize (k n) F) (ξ t)) (a (ξ t))‖ ≤
          (La : ℝ) * (LF : ℝ) * r n := by
      rw [← inner_gradient_left, real_inner_comm]
      simpa only [Real.norm_eq_abs] using
        transport_commutator_bound ho ha hF htransport (k n)
          hksmooth hkcompact hrpos.le hsup (hxin t ht)
    have hcurve := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
      hcurveDeriv hderivBound (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv)
    have hcurve' :
        ‖LipschitzAnalysis.regularize (k n) F (ξ v) -
          LipschitzAnalysis.regularize (k n) F (ξ u)‖ ≤
            ((La : ℝ) * (LF : ℝ) * r n) * (v - u) := by
      calc
        ‖LipschitzAnalysis.regularize (k n) F (ξ v) -
            LipschitzAnalysis.regularize (k n) F (ξ u)‖ =
            ‖LipschitzAnalysis.regularize (k n) F (ξ u) -
              LipschitzAnalysis.regularize (k n) F (ξ v)‖ := norm_sub_rev _ _
        _ ≤ ((La : ℝ) * (LF : ℝ) * r n) * ‖u - v‖ := by
          simpa only [Function.comp_apply] using hcurve
        _ = ((La : ℝ) * (LF : ℝ) * r n) * (v - u) := by
          rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr huv)]
          ring
    have herr (t : ℝ) (ht : t ∈ Icc u v) :
        ‖LipschitzAnalysis.regularize (k n) F (ξ t) - F (ξ t)‖ ≤
          (LF : ℝ) * r n :=
      LipschitzAnalysis.regularize_error_on (k n)
        hksmooth.continuous hF hrpos.le hsup (hxin t ht)
    have hv := herr v (right_mem_Icc.mpr huv)
    have hu := herr u (left_mem_Icc.mpr huv)
    have hv' : ‖F (ξ v) - LipschitzAnalysis.regularize (k n) F (ξ v)‖ ≤
        (LF : ℝ) * r n := by
      calc
        _ = ‖LipschitzAnalysis.regularize (k n) F (ξ v) - F (ξ v)‖ := norm_sub_rev _ _
        _ ≤ _ := hv
    calc
      ‖F (ξ v) - F (ξ u)‖ =
          ‖(F (ξ v) - LipschitzAnalysis.regularize (k n) F (ξ v)) +
            (LipschitzAnalysis.regularize (k n) F (ξ v) -
              LipschitzAnalysis.regularize (k n) F (ξ u)) +
            (LipschitzAnalysis.regularize (k n) F (ξ u) - F (ξ u))‖ := by
              congr 1
              ring
      _ ≤ ‖F (ξ v) - LipschitzAnalysis.regularize (k n) F (ξ v)‖ +
            ‖LipschitzAnalysis.regularize (k n) F (ξ v) -
              LipschitzAnalysis.regularize (k n) F (ξ u)‖ +
            ‖LipschitzAnalysis.regularize (k n) F (ξ u) - F (ξ u)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (LF : ℝ) * r n + ((La : ℝ) * (LF : ℝ) * r n) * (v - u) +
            (LF : ℝ) * r n := by
              gcongr
      _ = (2 * (LF : ℝ) + (v - u) * (La : ℝ) * (LF : ℝ)) * r n := by ring
  have hlim : Tendsto
      (fun n => (2 * (LF : ℝ) + (v - u) * (La : ℝ) * (LF : ℝ)) * r n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      hr.const_mul (2 * (LF : ℝ) + (v - u) * (La : ℝ) * (LF : ℝ))
  have hnonpos : ‖F (ξ v) - F (ξ u)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim hevent
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnonpos (norm_nonneg _)))

end HotSpots.WeakTransport
