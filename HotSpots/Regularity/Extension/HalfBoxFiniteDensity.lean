import HotSpots.Regularity.Extension.FiniteSmoothPairs
import HotSpots.Regularity.Extension.WeakArrayTranslationLimit
import HotSpots.Regularity.Extension.HalfBoxNormalBuffer
import HotSpots.Regularity.DifferenceQuotients.BoundedVolumePullback
import HotSpots.Regularity.DifferenceQuotients.RectangleDifferenceIdentity

/-! Positive normal translation followed by a smaller interior mollifier
gives density through every finite order, up to the physical flat face. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Rectangles
variable {n m : ℕ} {r R : ℝ}

def normalParameter (r R : ℝ) (j : ℕ) : ℝ := ((R - r) / 4) * (1 / 2 : ℝ) ^ j

theorem normalParameter_bounds (hrR : r < R) (j : ℕ) :
    0 < normalParameter r R j ∧ r + 2 * normalParameter r R j < R := by
  have hp : 0 < (1 / 2 : ℝ) ^ j := pow_pos (by norm_num) _
  have hle : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp only [normalParameter]
  constructor
  · exact mul_pos (by linarith) hp
  · nlinarith

theorem normalParameter_tendsto (r R : ℝ) : Tendsto (normalParameter r R) atTop (𝓝 0) := by
  have hp : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [normalParameter, mul_zero] using! hp.const_mul ((R - r) / 4)

theorem halfBox_finite_density (hrR : r < R) (u : WeakArray.graph (halfBox n R) m) :
    ∃ (hsub : halfBox n r ⊆ halfBox n R) (z : ℕ → WeakArray.graph (halfBox n r) m)
      (f : ℕ → Space (n + 1) → ℝ),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        WeakArray.scalarMap (halfBox n r) m (z j) =ᵐ[volume.restrict (halfBox n r)] f j) ∧
      Tendsto z atTop (𝓝 (WeakArray.restrict hsub u)) := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  let a : ℕ → Space (n + 1) := fun j => normalParameter r R j • EuclideanSpace.single (Fin.last n) 1
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [zero_smul] using (normalParameter_tendsto r R).smul_const
      (EuclideanSpace.single (Fin.last n) 1 : Space (n + 1))
  have hshift (j : ℕ) : halfBox n r ⊆ Translation.domain (a j) (halfBox n R) :=
    halfBox_normal_shift (normalParameter_bounds hrR j).1 (normalParameter_bounds hrR j).2
  have ht := WeakArrayTranslation.restricted_tendsto (halfBox_open n R).measurableSet
    (halfBox_open n r).measurableSet hsub ha hshift u
  have hc : WeakArray.restrict hsub u ∈ closure (WeakArray.smoothPairs (halfBox n r) m) := by
    apply isClosed_closure.mem_of_tendsto ht
    apply Eventually.of_forall
    intro j
    have ho := Translation.domain_open (a j) (halfBox_open n R)
    have hb := VolumePullback.preimage_bounded (Homeomorph.addRight (a j)) (halfBox_bounded n R)
    apply WeakArray.restrict_mem_closure_smoothPairs ho.measurableSet hb
      (halfBox_open n r).measurableSet (hshift j) (half_pos (normalParameter_bounds hrR j).1)
    intro x hx
    exact halfBox_normal_buffer (normalParameter_bounds hrR j).1 (normalParameter_bounds hrR j).2
      (subset_closure hx)
  obtain ⟨z, f, hs, hz⟩ := WeakArray.exists_smooth_sequence hc
  exact ⟨hsub, z, f, hs, hz⟩

end HotSpots.Rectangles
