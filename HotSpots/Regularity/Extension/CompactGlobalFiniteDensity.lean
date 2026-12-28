import HotSpots.Regularity.Extension.CompactExtensionIdentities
import HotSpots.Regularity.Extension.FullBoxFiniteDensity
import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! Compactly supported global finite arrays have actual global smooth
approximants in every recorded derivative, with one common compact support. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace HotSpots.WeakArray
open Rectangles
variable {d m : ℕ} {K : Set (Space d)}

theorem compact_global_finite_density (hK : IsCompact K) :
    ∃ S : Set (Space d), IsCompact S ∧ ∀ u : graph (univ : Set (Space d)) m,
      (∀ᵐ x ∂volume.restrict univ, x ∉ K → scalarMap univ m u x = 0) →
      ∃ φ : ℕ → SmoothWeakArray.Test d, (∀ j, tsupport (φ j) ⊆ S) ∧
        Tendsto (fun j => SmoothWeakArray.onArray univ m (φ j)) atTop (𝓝 u) := by
  obtain ⟨r, hr, hnorm⟩ := hK.isBounded.exists_pos_norm_lt
  have hKU : K ⊆ fullBox d r := by
    intro x hx i
    have hi : |x i| < r := (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans_lt (hnorm x hx)
    exact abs_lt.mp hi
  let U := fullBox d r
  have hU : IsOpen U := box_open _ _
  have hbU : Bornology.IsBounded U := box_bounded _ _
  obtain ⟨χ, hχ, hcχ, hsχ, _, δ, hδ, hχone⟩ := Mollification.exists_compact_cutoff hK hU hbU hKU
  let η : SmoothCutoff.Coefficient d := ⟨χ, hχ, hcχ, subset_univ _⟩
  have hone : ∀ x ∈ K, η x = 1 := fun x hx => hχone x (self_subset_cthickening K hx)
  refine ⟨tsupport η, η.compact, ?_⟩
  intro u hz
  let V := fullBox d (r + 1)
  obtain ⟨hUV, z, f, hf, ht⟩ := fullBox_finite_density (show r < r + 1 by linarith)
    (restrict (subset_univ V) u)
  let φ : ℕ → SmoothWeakArray.Test d := fun j => ⟨f j, (hf j).1, (hf j).2.1, subset_univ _⟩
  have he (j : ℕ) : z j = SmoothWeakArray.onArray U m (φ j) :=
    SmoothWeakArray.eq_of_scalar_ae hU (z j) (φ j) (hf j).2.2
  let E := compactExtension (m := m) hU hbU η hsχ
  have hE (j : ℕ) : E (z j) = SmoothWeakArray.onArray univ m (SmoothWeakArray.mul η (φ j)) := by
    rw [he j]
    exact compactExtension_smooth hU hbU η hsχ (φ j)
  have hlim : E (restrict hUV (restrict (subset_univ V) u)) = u := by
    rw [restrict_trans]
    exact compactExtension_supported hU hbU η hsχ hone u hz
  refine ⟨fun j => SmoothWeakArray.mul η (φ j), fun j => SmoothWeakArray.mul_tsupport η (φ j), ?_⟩
  have h := E.continuous.tendsto (restrict hUV (restrict (subset_univ V) u)) |>.comp ht
  simpa only [Function.comp_def, hE, hlim] using h

end HotSpots.WeakArray
