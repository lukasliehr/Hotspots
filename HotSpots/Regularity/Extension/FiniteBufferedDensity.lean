import HotSpots.Regularity.Extension.FiniteMollificationLimit
import HotSpots.Regularity.Extension.BufferedKernels

/-! An explicit smooth sequence approximates every finite derivative array
on an arbitrary subset with a fixed positive interior buffer. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.WeakArrayMollification
open Mollification
variable {d m : ℕ} {O D : Set (Space d)}

theorem exists_buffered_approximation (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hD : MeasurableSet D) {b : ℝ} (hb : 0 < b) (hbuffer : ∀ x ∈ D, closedBall x b ⊆ O)
    (u : WeakArray.graph O m) :
    ∃ (hDO : D ⊆ O) (z : ℕ → WeakArray.graph D m) (f : ℕ → Space d → ℝ),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        WeakArray.scalarMap D m (z j) =ᵐ[volume.restrict D] f j) ∧
      Tendsto z atTop (𝓝 (WeakArray.restrict hDO u)) := by
  have hDO : D ⊆ O := fun x hx => hbuffer x hx (mem_closedBall_self hb.le)
  let k : ℕ → ProbabilityKernel d := fun j => ProbabilityKernel.ofBump (bufferedBump d hb j)
  have hk (j : ℕ) : ContDiff ℝ ∞ (k j) := (bufferedBump d hb j).contDiff_normed
  have hkc (j : ℕ) : HasCompactSupport (k j) := (bufferedBump d hb j).hasCompactSupport_normed
  have hs (j : ℕ) : tsupport (k j) ⊆ closedBall (0 : Space d) (bufferedBump d hb j).rOut := by
    rw [ProbabilityKernel.ofBump_tsupport]
  have hsupport (j : ℕ) (x : Space d) (hx : x ∈ D) : tsupport (fun y => k j (x - y)) ⊆ O :=
    (translated_kernel_support (hs j) x).trans
      ((closedBall_subset_closedBall (bufferedBump_radius_le d hb j)).trans (hbuffer x hx))
  refine ⟨hDO, fun j => onArray hO hbO hD (hk j) (hkc j) (hsupport j) u,
    fun j => mollify O (k j) (u.val (WeakArray.root d m)), ?_, ?_⟩
  · intro j
    exact ⟨mollify_contDiff hO (Lp.memLp _) (hk j) (hkc j), mollify_compactSupport hbO (hkc j) _,
      onArray_component_ae hO hbO hD (hk j) (hkc j) (hsupport j) u (WeakArray.root d m)⟩
  · exact onArray_tendsto hO hbO hD hDO k hk hkc _ (bufferedBump_radius_tendsto d hb) hs hsupport u

end HotSpots.WeakArrayMollification
