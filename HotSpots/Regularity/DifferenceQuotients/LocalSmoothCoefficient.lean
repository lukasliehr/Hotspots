import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! A smooth coefficient defined near a compact coordinate set can be made
globally smooth without changing it there, by an actual interior cutoff. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.Mollification
variable {d : ℕ} {U K : Set (Space d)} {f : Space d → ℝ}

theorem exists_smooth_extension (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : Space d → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ x ∈ K, F x = f x := by
  obtain ⟨χ, hχ, hcχ, hsχ, _, δ, hδ, hone⟩ := exists_compact_cutoff hK hU hbU hKU
  refine ⟨χ * f, ?_, hcχ.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · have hzero : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsχ h))
      have he : χ * f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hzero] with y hy
        simp only [Pi.mul_apply, hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x hx
    change χ x * f x = f x
    rw [hone x (self_subset_cthickening (δ := δ) K hx), one_mul]

end HotSpots.Mollification
