import HotSpots.Sobolev.WeakGradient.SmoothGradient
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Weak derivatives of scalar Lipschitz functions

Differentiate an integral of translates using the integrable Lipschitz bound.
Comparing with differentiation of its smooth compact convolution factor gives
integration by parts, without requiring pointwise differentiability everywhere.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution NNReal

namespace HotSpots.LipschitzAnalysis

variable {d : ℕ} {L : ℝ≥0} {f φ : Space d → ℝ}

theorem hasFDerivAt_integral_translate (hf : LipschitzWith L f)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x • fderiv ℝ f x) volume ∧
      HasFDerivAt (fun z => ∫ x, φ x * f (x + z))
        (∫ x, φ x • fderiv ℝ f x) (0 : Space d) := by
  apply hasFDerivAt_integral_of_dominated_loc_of_lip
    (s := univ) (bound := fun x => (L : ℝ) * ‖φ x‖) (by simp)
  · exact Eventually.of_forall fun z =>
      (hφ.mul (hf.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · have he : (fun x : Space d => φ x * f (x + 0)) = φ * f := by ext x; simp
    rw [he]
    exact (hφ.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact hφ.aestronglyMeasurable.smul (measurable_fderiv ℝ f).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg _))]
    calc
      ‖φ x‖ * ‖f (x + z) - f (x + w)‖ ≤
          ‖φ x‖ * ((L : ℝ) * ‖(x + z) - (x + w)‖) := by
        gcongr
        exact hf.norm_sub_le _ _
      _ = (L : ℝ) * ‖φ x‖ * ‖z - w‖ := by
        rw [add_sub_add_left_eq_sub]
        ring
  · exact (hφ.integrable_of_hasCompactSupport hc).norm.const_mul _
  · filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
    have hd0 : HasFDerivAt f (fderiv ℝ f x) (x + 0) := by simpa using hx.hasFDerivAt
    have hd := hd0.comp (0 : Space d)
      ((hasFDerivAt_const x (0 : Space d)).add (hasFDerivAt_id (0 : Space d)))
    convert hd.const_smul (φ x) using 1 <;> simp [Function.comp_def]
    ext z
    rfl

theorem integral_mul_fderiv (hf : LipschitzWith L f)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : Space d) :
    (∫ x, f x * fderiv ℝ φ x v) = -(∫ x, fderiv ℝ f x v * φ x) := by
  let ψ : Space d → ℝ := fun x => φ (-x)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp contDiff_neg
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.neg (Space d))
  have hfL : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hI := hasFDerivAt_integral_translate hf hφ.continuous hc
  have hconv : (fun z : Space d => ∫ x, φ x * f (x + z)) =
      f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ := by
    funext z
    rw [convolution_eq_swap]
    change (∫ x, φ x * f (x + z)) = ∫ x, f (z - x) * ψ x
    rw [← integral_neg_eq_self (fun x : Space d => f (z - x) * ψ x)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [ψ, add_comm, mul_comm]
  have hd := hcψ.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hfL hψ (0 : Space d)
  rw [hconv] at hI
  have he := congrArg (fun A : Space d →L[ℝ] ℝ => A v) (hI.2.unique hd)
  rw [ContinuousLinearMap.integral_apply hI.1,
    convolution_precompR_apply _ hfL (hcψ.fderiv ℝ)
      (hψ.continuous_fderiv one_ne_zero), convolution_def] at he
  have hψd (x : Space d) : fderiv ℝ ψ (-x) v = -(fderiv ℝ φ x v) := by
    have hdx : HasFDerivAt φ (fderiv ℝ φ x) (-(-x)) := by
      simpa using (hφ.differentiable one_ne_zero x).hasFDerivAt
    have hh := hdx.comp (-x) ((hasFDerivAt_id (-x)).neg)
    simpa [ψ, Function.comp_def] using congrArg (fun A : Space d →L[ℝ] ℝ => A v) hh.fderiv
  simp only [smul_apply, smul_eq_mul, zero_sub, hψd,
    ContinuousLinearMap.lsmul_apply, mul_neg, integral_neg] at he
  calc
    (∫ x, f x * fderiv ℝ φ x v) = -(∫ x, φ x * fderiv ℝ f x v) := by linarith
    _ = _ := by congr 1; apply integral_congr_ae; exact Eventually.of_forall fun x => mul_comm _ _

theorem fderiv_eqOn_open {O : Set (Space d)} (ho : IsOpen O)
    {g : Space d → ℝ} (he : EqOn f g O) {x : Space d} (hx : x ∈ O) :
    fderiv ℝ f x = fderiv ℝ g x :=
  (show f =ᶠ[𝓝 x] g from (ho.eventually_mem hx).mono fun _ hy => he hy).fderiv_eq

/-- The local weak identity does not assume that the domain or function is globally L2. -/
theorem setIntegral_mul_fderiv {O : Set (Space d)} (ho : IsOpen O)
    (hf : LipschitzOnWith L f O) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) (v : Space d) :
    (∫ x in O, f x * fderiv ℝ φ x v) = -(∫ x in O, fderiv ℝ f x v * φ x) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  have hl : (∫ x in O, f x * fderiv ℝ φ x v) = ∫ x, g x * fderiv ℝ φ x v := by
    calc
      _ = ∫ x in O, g x * fderiv ℝ φ x v := by
        apply setIntegral_congr_fun ho.measurableSet
        intro x hx
        change f x * _ = g x * _
        rw [he hx]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
        simp
  have hr : (∫ x in O, fderiv ℝ f x v * φ x) = ∫ x, fderiv ℝ g x v * φ x := by
    calc
      _ = ∫ x in O, fderiv ℝ g x v * φ x := by
        apply setIntegral_congr_fun ho.measurableSet
        intro x hx
        change fderiv ℝ f x v * _ = fderiv ℝ g x v * _
        rw [fderiv_eqOn_open ho he hx]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  rw [hl, hr]
  exact integral_mul_fderiv hg hφ hc v

theorem ae_differentiableAt_on {O : Set (Space d)} (ho : IsOpen O)
    (hf : LipschitzOnWith L f O) :
    ∀ᵐ x ∂volume.restrict O, DifferentiableAt ℝ f x := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  filter_upwards [ae_restrict_mem ho.measurableSet,
    ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume))] with x hx hd
  exact hd.congr_of_eventuallyEq ((ho.eventually_mem hx).mono fun _ hy => he hy)

theorem norm_gradient_le (hf : LipschitzWith L f) (x : Space d) :
    ‖gradient f x‖ ≤ (L : ℝ) := by
  rw [gradient, (InnerProductSpace.toDual ℝ (Space d)).symm.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hf

theorem norm_gradient_le_on {O : Set (Space d)} (ho : IsOpen O)
    (hf : LipschitzOnWith L f O) {x : Space d} (hx : x ∈ O) :
    ‖gradient f x‖ ≤ (L : ℝ) := by
  rw [gradient, (InnerProductSpace.toDual ℝ (Space d)).symm.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hx) hf

theorem measurable_gradient (f : Space d → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem hasH1Gradient_of_lipschitzOn {O : Set (Space d)} (ho : IsOpen O)
    (hf : LipschitzOnWith L f O) (hf₂ : MemLp f 2 (volume.restrict O))
    (hg₂ : MemLp (gradient f) 2 (volume.restrict O)) :
    HasH1Gradient O f (gradient f) := by
  refine ⟨hf₂, hg₂, ?_⟩
  intro φ hφ hc hs v
  simp_rw [inner_gradient_left]
  exact setIntegral_mul_fderiv ho hf (hφ.of_le (by simp)) hc hs v

theorem hasH1Gradient_of_lipschitzOn_finite {O : Set (Space d)} (ho : IsOpen O)
    [IsFiniteMeasure (volume.restrict O)] (hf : LipschitzOnWith L f O)
    (hf₂ : MemLp f 2 (volume.restrict O)) : HasH1Gradient O f (gradient f) := by
  apply hasH1Gradient_of_lipschitzOn ho hf hf₂
  apply MemLp.of_bound (measurable_gradient f).aestronglyMeasurable (L : ℝ)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact norm_gradient_le_on ho hf hx

/-- All L2 hypotheses follow on a bounded open domain. -/
theorem hasH1Gradient_of_lipschitzOn_bounded {O : Set (Space d)} (ho : IsOpen O)
    (hb : Bornology.IsBounded O) (hf : LipschitzOnWith L f O) :
    HasH1Gradient O f (gradient f) := by
  let : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  apply hasH1Gradient_of_lipschitzOn_finite ho hf
  obtain ⟨g, hg, he⟩ := hf.extend_real
  obtain ⟨C, hC⟩ := (hb.isCompact_closure.image hg.continuous).isBounded.exists_norm_le
  have hg₂ : MemLp g 2 (volume.restrict O) := by
    apply MemLp.of_bound hg.continuous.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hC _ (mem_image_of_mem g (subset_closure hx))
  apply hg₂.ae_eq
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact (he hx).symm

theorem hasH1Gradient_on_bounded_subdomain {O D : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hDO : D ⊆ O)
    (hf : LipschitzOnWith L f O) : HasH1Gradient D f (gradient f) :=
  hasH1Gradient_of_lipschitzOn_bounded hD hb (hf.mono hDO)

end HotSpots.LipschitzAnalysis
