import HotSpots.Sobolev.Approximation.MollificationGradient
import HotSpots.Sobolev.Approximation.SobolevConvergence

/-! L² approximation of both components of a weak pair with an interior buffer. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology Convolution ContDiff

namespace HotSpots.Mollification

variable {d : ℕ} {D O : Set (Space d)}

theorem mollify_eq_convolution (ρ f : Space d → ℝ) :
    mollify O ρ f = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] O.indicator f := by
  funext x
  rw [mollify, convolution_def, convolution_eq_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_comm _ _

theorem scalar_error_tendsto {ι : Type*} {l : Filter ι}
    (k : ι → ProbabilityKernel d) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i, tsupport (k i) ⊆ closedBall (0 : Space d) (r i))
    (hO : MeasurableSet O) (hD : MeasurableSet D) (hDO : D ⊆ O)
    {f : Space d → ℝ} (hf : MemLp f 2 (volume.restrict O)) :
    Tendsto (fun i => ∫ x in D, ‖mollify O (k i) f x - f x‖ ^ 2) l (𝓝 0) := by
  have hF := (memLp_indicator_iff_restrict hO).mpr hf
  apply (ProbabilityKernel.convolution_local_error_tendsto k r hr hs hF D).congr'
  exact Eventually.of_forall fun i => by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [mollify_eq_convolution, indicator_of_mem (hDO hx)]

theorem gradient_error_tendsto {ι : Type*} {l : Filter ι}
    (k : ι → ProbabilityKernel d) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i, tsupport (k i) ⊆ closedBall (0 : Space d) (r i))
    (hk : ∀ i, ContDiff ℝ ∞ (k i)) (hkc : ∀ i, HasCompactSupport (k i))
    (hO : MeasurableSet O) (hD : MeasurableSet D) {b : ℝ} (hb : 0 < b)
    (hbuffer : ∀ x ∈ D, closedBall x b ⊆ O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G) :
    Tendsto (fun i => ∫ x in D, ‖gradient (mollify O (k i) f) x - G x‖ ^ 2) l (𝓝 0) := by
  have hG := (memLp_indicator_iff_restrict hO).mpr hf.2.1
  apply (ProbabilityKernel.convolution_local_error_tendsto k r hr hs hG D).congr'
  filter_upwards [hr.eventually (gt_mem_nhds hb)] with i hi
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  have hDO : x ∈ O := hbuffer x hx (mem_closedBall_self hb.le)
  have htest : tsupport (fun y => k i (x - y)) ⊆ O :=
    (translated_kernel_support (hs i) x).trans
      ((closedBall_subset_closedBall hi.le).trans (hbuffer x hx))
  rw [mollify_gradient_eq_convolution hO hf (hk i) (hkc i) x htest, indicator_of_mem hDO]

theorem mollify_admissible (hO : MeasurableSet O) (hOb : Bornology.IsBounded O)
    {ρ f : Space d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : MemLp f 2 (volume.restrict O)) :
    ContDiff ℝ ∞ (mollify O ρ f) ∧ HasCompactSupport (mollify O ρ f) ∧
      HasH1Gradient D (mollify O ρ f) (gradient (mollify O ρ f)) := by
  have hs := mollify_contDiff hO hf hρ hc
  have hsc := mollify_compactSupport hOb hc f
  exact ⟨hs, hsc, hasH1Gradient_test hs hsc⟩

/-- A concrete smooth compact sequence approximating the weak pair on every buffered subdomain. -/
theorem exists_smooth_approximation (hO : MeasurableSet O) (hOb : Bornology.IsBounded O)
    (hD : MeasurableSet D) {b : ℝ} (hb : 0 < b) (hbuffer : ∀ x ∈ D, closedBall x b ⊆ O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G) :
    ∃ u : ℕ → Space d → ℝ,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧ HasH1Gradient D (u n) (gradient (u n))) ∧
      Tendsto (fun n => ∫ x in D, ‖u n x - f x‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x in D, ‖gradient (u n) x - G x‖ ^ 2) atTop (𝓝 0) := by
  let k : ℕ → ProbabilityKernel d := fun n => ProbabilityKernel.ofBump (bump d n)
  have hrad (n : ℕ) : tsupport (k n) ⊆ closedBall (0 : Space d) (bump d n).rOut := by
    rw [ProbabilityKernel.ofBump_tsupport]
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := (bump d n).contDiff_normed
  have hkc (n : ℕ) : HasCompactSupport (k n) := (bump d n).hasCompactSupport_normed
  have hDO : D ⊆ O := fun x hx => hbuffer x hx (mem_closedBall_self hb.le)
  exact ⟨fun n => mollify O (k n) f,
    fun n => mollify_admissible hO hOb (hk n) (hkc n) hf.1,
    scalar_error_tendsto k _ (bump_rOut_tendsto d) hrad hO hD hDO hf.1,
    gradient_error_tendsto k _ (bump_rOut_tendsto d) hrad hk hkc hO hD hb hbuffer hf⟩

theorem exists_smooth_graph_approximation (hO : MeasurableSet O) (hOb : Bornology.IsBounded O)
    (hD : MeasurableSet D) {b : ℝ} (hb : 0 < b) (hbuffer : ∀ x ∈ D, closedBall x b ⊆ O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G) :
    ∃ (hfD : HasH1Gradient D f G) (u : ℕ → Space d → ℝ)
      (hu : ∀ n, HasH1Gradient D (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      Tendsto (fun n => Sobolev.ofHasH1Gradient (hu n)) atTop (𝓝 (Sobolev.ofHasH1Gradient hfD)) := by
  have hfD : HasH1Gradient D f G :=
    hf.restrict (fun x hx => hbuffer x hx (mem_closedBall_self hb.le))
  obtain ⟨u, hu, hs, hg⟩ := exists_smooth_approximation hO hOb hD hb hbuffer hf
  exact ⟨hfD, u, fun n => (hu n).2.2, fun n => ⟨(hu n).1, (hu n).2.1⟩,
    Sobolev.ofHasH1Gradient_tendsto (fun n => (hu n).2.2) hfD hs hg⟩

end HotSpots.Mollification
