import HotSpots.Sobolev.Approximation.ProbabilityKernel

/-! Full vector gradient transfer and compact support for mollified weak pairs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology Convolution ContDiff

namespace HotSpots.Mollification

variable {d : ℕ} {K : Set (Space d)}

theorem zeroExtension_compactSupport (hK : Bornology.IsBounded K) {E : Type*} [Zero E]
    (f : Space d → E) : HasCompactSupport (K.indicator f) := by
  apply HasCompactSupport.intro hK.isCompact_closure
  intro x hx
  exact indicator_of_notMem (fun h => hx (subset_closure h)) f

theorem mollify_compactSupport (hK : Bornology.IsBounded K) {ρ : Space d → ℝ}
    (hc : HasCompactSupport ρ) (f : Space d → ℝ) : HasCompactSupport (mollify K ρ f) :=
  (zeroExtension_compactSupport hK f).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc

theorem mollify_gradient_eq_convolution (hK : MeasurableSet K) {ρ f : Space d → ℝ}
    {G : Space d → Space d} (hf : HasH1Gradient K f G) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (x : Space d)
    (hs : tsupport (fun y => ρ (x - y)) ⊆ K) :
    gradient (mollify K ρ f) x =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator G) x := by
  have hG : MemLp (K.indicator G) 2 volume := (memLp_indicator_iff_restrict hK).mpr hf.2.1
  have hconv := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hρ.continuous (hG.locallyIntegrable (by norm_num)) x
  have hInt : Integrable (fun y => ρ (x - y) • K.indicator G y) volume := hconv.integrable_swap
  apply ext_inner_right ℝ
  intro v
  calc
    inner ℝ (gradient (mollify K ρ f) x) v =
        ∫ y in K, inner ℝ (G y) v * ρ (x - y) := by
      rw [inner_gradient_left, mollify_fderiv_weak hK hf hρ hc x v hs]
    _ = ∫ y, inner ℝ v (ρ (x - y) • K.indicator G y) := by
      rw [← integral_indicator hK]
      congr 1
      funext y
      by_cases hy : y ∈ K
      · simp only [indicator_of_mem hy, real_inner_smul_right, real_inner_comm v, mul_comm]
      · simp only [indicator_of_notMem hy, smul_zero, inner_zero_right]
    _ = inner ℝ v ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator G) x) := by
      rw [convolution_eq_swap]
      exact (innerSL ℝ v).integral_comp_comm hInt
    _ = _ := real_inner_comm _ _

end HotSpots.Mollification
