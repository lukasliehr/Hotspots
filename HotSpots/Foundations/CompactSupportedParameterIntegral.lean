import HotSpots.Foundations.CompactParameterIntegral
import HotSpots.Foundations.WeakAffinePullback
import HotSpots.Foundations.SmoothGradient

/-! Differentiate an integral over a fixed measure supported in a compact
set. The bound is constructed on a compact parameter neighborhood. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {d : ℕ} {μ : Measure (Space d)} [IsFiniteMeasure μ]

theorem compact_supported_integrable {K : Set (Space d)} (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) {f : Space d → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hμ.mono fun x hx => hC x hx)

theorem compactSupportedParameterIntegral_hasDerivAt
    {K : Set (Space d)} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {F F' : ℝ → Space d → ℝ}
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ a x, HasDerivAt (fun b => F b x) (F' a x) a) (a : ℝ) :
    HasDerivAt (fun b => ∫ x, F b x ∂μ) (∫ x, F' a x ∂μ) a := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hF'.continuousOn : ContinuousOn (Function.uncurry F') (Icc (a - 1) (a + 1) ×ˢ K))
  have hs : Icc (a - 1) (a + 1) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hcont (b : ℝ) : Continuous (F b) := hF.comp (continuous_const.prodMk continuous_id)
  have hcont' (b : ℝ) : Continuous (F' b) := hF'.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ => C)
    hs (Eventually.of_forall fun b => (hcont b).aestronglyMeasurable)
    (compact_supported_integrable hK hμ (hcont a)) (hcont' a).aestronglyMeasurable
    ?_ (integrable_const C) ?_).2
  · filter_upwards [hμ] with x hx
    intro b hb
    exact hC (b, x) ⟨hb, hx⟩
  · exact Eventually.of_forall fun x b _ => hd b x

theorem homothety_integral_hasDerivAt {K : Set (Space d)}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {f : Space d → ℝ}
    (hf : ContDiff ℝ 1 f) (a : Space d) :
    HasDerivAt (fun t => ∫ x, f (ConvexDomain.homothety a t x) ∂μ)
      (∫ x, inner ℝ (gradient f x) (x - a) ∂μ) (1 : ℝ) := by
  let F : ℝ → Space d → ℝ := fun t x => f (ConvexDomain.homothety a t x)
  let F' : ℝ → Space d → ℝ := fun t x =>
    inner ℝ (gradient f (ConvexDomain.homothety a t x)) (x - a)
  have hA : Continuous (fun z : ℝ × Space d => ConvexDomain.homothety a z.1 z.2) := by
    unfold ConvexDomain.homothety
    fun_prop
  have hF : Continuous (Function.uncurry F) := hf.continuous.comp hA
  have hF' : Continuous (Function.uncurry F') :=
    ((continuous_gradient hf).comp hA).inner (continuous_snd.sub continuous_const)
  have hd (t : ℝ) (x : Space d) : HasDerivAt (fun s => F s x) (F' t x) t := by
    have ha : HasDerivAt (fun s : ℝ => ConvexDomain.homothety a s x) (x - a) t := by
      simpa only [ConvexDomain.homothety, one_smul] using!
        ((hasDerivAt_id t).smul_const (x - a)).const_add a
    simpa only [F, F', Function.comp_def, inner_gradient_left] using!
      ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ha)
  simpa only [F, F', ConvexDomain.homothety, one_smul, add_sub_cancel] using!
    compactSupportedParameterIntegral_hasDerivAt hK hμ hF hF' hd (1 : ℝ)

end HotSpots
