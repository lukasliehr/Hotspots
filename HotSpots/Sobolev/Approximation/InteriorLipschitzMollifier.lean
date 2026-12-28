import HotSpots.Sobolev.Approximation.ScaledMollifier
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior mollification on arbitrary open domains

The interior is defined by distance greater than the kernel radius from the
complement. Scalar Lipschitz extension is used in the proofs, and agreement
of the actual integrands shows that the convolution is independent of it.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.LipschitzAnalysis

variable {d : ℕ} {L : ℝ≥0} {O : Set (Space d)} {f g ρ : Space d → ℝ} {δ : ℝ}

def kernelInterior (O : Set (Space d)) (δ : ℝ) : Set (Space d) :=
  (cthickening δ Oᶜ)ᶜ

theorem kernelInterior_open (O : Set (Space d)) (δ : ℝ) :
    IsOpen (kernelInterior O δ) := isClosed_cthickening.isOpen_compl

theorem mem_kernelInterior_iff (x : Space d) :
    x ∈ kernelInterior O δ ↔ ENNReal.ofReal δ < infEDist x Oᶜ := by
  simp only [kernelInterior, mem_compl_iff, mem_cthickening_iff, not_le]

theorem kernelInterior_buffer {x : Space d} (hx : x ∈ kernelInterior O δ) :
    closedBall x δ ⊆ O := by
  intro y hy
  by_contra hn
  have hb : infEDist x Oᶜ ≤ ENNReal.ofReal δ := by
    apply (infEDist_le_edist_of_mem hn).trans
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mem_closedBall, dist_comm] using hy
  exact (not_le.mpr ((mem_kernelInterior_iff x).mp hx)) hb

theorem kernelInterior_subset (hδ : 0 ≤ δ) : kernelInterior O δ ⊆ O := by
  intro x hx
  exact kernelInterior_buffer hx (by simpa only [mem_closedBall, dist_self])

theorem sub_mem_of_kernel_support (hs : tsupport ρ ⊆ closedBall (0 : Space d) δ)
    {x h : Space d} (hx : x ∈ kernelInterior O δ) (hh : h ∈ tsupport ρ) : x - h ∈ O := by
  apply kernelInterior_buffer hx
  have hb : ‖h‖ ≤ δ := by simpa using hs hh
  simpa only [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hb

theorem regularize_eqOn (he : EqOn f g O)
    (hs : tsupport ρ ⊆ closedBall (0 : Space d) δ) :
    EqOn (regularize ρ f) (regularize ρ g) (kernelInterior O δ) := by
  intro x hx
  rw [regularize_integral, regularize_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun h => by
    change ρ h * f (x - h) = ρ h * g (x - h)
    by_cases hh : h ∈ tsupport ρ
    · rw [he (sub_mem_of_kernel_support hs hx hh)]
    · rw [image_eq_zero_of_notMem_tsupport hh, zero_mul, zero_mul]

theorem regularize_contDiffOn (hf : LipschitzOnWith L f O)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : tsupport ρ ⊆ closedBall (0 : Space d) δ) :
    ContDiffOn ℝ ∞ (regularize ρ f) (kernelInterior O δ) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  exact (regularize_contDiff hg hρ hc).contDiffOn.congr (regularize_eqOn he hs)

theorem regularize_gradient_on (ho : IsOpen O) (hf : LipschitzOnWith L f O)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : tsupport ρ ⊆ closedBall (0 : Space d) δ)
    {x : Space d} (hx : x ∈ kernelInterior O δ) :
    gradient (regularize ρ f) x = ∫ h, ρ h • gradient f (x - h) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  have hd : gradient (regularize ρ f) x = gradient (regularize ρ g) x := by
    unfold gradient
    rw [fderiv_eqOn_open (kernelInterior_open O δ) (regularize_eqOn he hs) hx]
  rw [hd, regularize_gradient hg hρ hc]
  apply integral_congr_ae
  exact Eventually.of_forall fun h => by
    change ρ h • gradient g (x - h) = ρ h • gradient f (x - h)
    by_cases hh : h ∈ tsupport ρ
    · unfold gradient
      rw [fderiv_eqOn_open ho he (sub_mem_of_kernel_support hs hx hh)]
    · rw [image_eq_zero_of_notMem_tsupport hh, zero_smul, zero_smul]

theorem regularize_error_on (k : Mollification.ProbabilityKernel d) (hk : Continuous k)
    (hf : LipschitzOnWith L f O) (hδ : 0 ≤ δ)
    (hs : tsupport k ⊆ closedBall (0 : Space d) δ)
    {x : Space d} (hx : x ∈ kernelInterior O δ) :
    ‖regularize k f x - f x‖ ≤ (L : ℝ) * δ := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  rw [regularize_eqOn he hs hx, he (kernelInterior_subset hδ hx)]
  exact regularize_error k hk hg hs x

/-- The complete smoothness, uniform approximation and exact gradient conclusions
for the actual rescaled mollifier on the distance-defined interior. -/
theorem lipschitz_mollifier (ho : IsOpen O) (hf : LipschitzOnWith L f O)
    (k : Mollification.ProbabilityKernel d) (hk : ContDiff ℝ ∞ k)
    (hs : tsupport k ⊆ closedBall (0 : Space d) 1) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (regularize (scaledKernel k δ) f) (kernelInterior O δ) ∧
      ∀ x ∈ kernelInterior O δ,
        ‖regularize (scaledKernel k δ) f x - f x‖ ≤ (L : ℝ) * δ ∧
        gradient (regularize (scaledKernel k δ) f) x =
          ∫ h, scaledKernel k δ h • gradient f (x - h) := by
  have hρ := scaledKernel_contDiff hk δ
  have hc := scaledKernel_compactSupport hs hδ
  have hsup := scaledKernel_support hs hδ
  refine ⟨regularize_contDiffOn hf hρ hc hsup, ?_⟩
  intro x hx
  refine ⟨?_, regularize_gradient_on ho hf hρ hc hsup hx⟩
  exact regularize_error_on (scaledProbabilityKernel k hk hs hδ) hρ.continuous hf hδ.le hsup hx

end HotSpots.LipschitzAnalysis
