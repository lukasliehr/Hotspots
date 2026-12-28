import HotSpots.Regularity.Extension.HalfBoxFiniteExtension
import HotSpots.Regularity.Extension.CompactFiniteExtensionData
import HotSpots.Regularity.Extension.BoxClosureCutoff

/-! Constructed compact global finite-order extensions on literal half boxes
and interior boxes. All maps and support bounds are independent of the data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
open WeakArray FiniteReflection
variable {d n m : ℕ} {r R : ℝ}

theorem halfBox_compact_extension (hr : 0 < r) (hrR : r < R) :
    Nonempty (CompactExtensionData (halfBox n R) (halfBox n r) m) := by
  let s : ℝ := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans hrs
  let U := extendedBox n (negativeEdge m s) s
  have hU : IsOpen U := box_open _ _
  have hbU : Bornology.IsBounded U := box_bounded _ _
  obtain ⟨η, hηU, hηone⟩ := exists_halfBox_cutoff (n := n) (negativeEdge_neg m hs) hrs
  let E : graph (halfBox n R) m →L[ℝ] graph (univ : Set (Space (n + 1))) m :=
    (compactExtension hU hbU η hηU).comp (halfExtension hs hsR)
  refine ⟨⟨E, tsupport η, η.compact, ?_, ?_⟩⟩
  · intro u
    have hsubU : halfBox n r ⊆ U := subset_closure.trans (closure_halfBox_subset_extended (negativeEdge_neg m hs) hrs)
    have hsubS : halfBox n r ⊆ halfBox n s := box_subset (halfLower_antitone hrs.le) (fun _ => hrs.le)
    have he := ae_restrict_of_ae_restrict_of_subset hsubU
      (compactExtension_scalar_inside hU hbU η hηU (halfExtension hs hsR u))
    have hf := ae_restrict_of_ae_restrict_of_subset hsubS (halfExtension_scalar_right hs hsR u)
    filter_upwards [he, hf, ae_restrict_mem (halfBox_open n r).measurableSet] with x hx hfx hm
    change scalarMap univ m (compactExtension hU hbU η hηU (halfExtension hs hsR u)) x = _
    rw [hx, hηone x (subset_closure hm), one_mul]
    simpa only using! hfx
  · intro u
    exact compactExtension_scalar_support hU hbU η hηU (halfExtension hs hsR u)

theorem fullBox_compact_extension (hrR : r < R) :
    Nonempty (CompactExtensionData (fullBox d R) (fullBox d r) m) := by
  obtain ⟨η, hηU, hηone⟩ := exists_fullBox_cutoff (d := d) hrR
  let hU : IsOpen (fullBox d R) := box_open _ _
  let hbU : Bornology.IsBounded (fullBox d R) := box_bounded _ _
  refine ⟨⟨compactExtension hU hbU η hηU, tsupport η, η.compact, ?_, compactExtension_scalar_support hU hbU η hηU⟩⟩
  intro u
  have hsub : fullBox d r ⊆ fullBox d R := subset_closure.trans (closure_fullBox_subset hrR)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (compactExtension_scalar_inside hU hbU η hηU u),
    ae_restrict_mem (box_open (fun _ : Fin d => -r) (fun _ => r)).measurableSet] with x hx hm
  rw [hx, hηone x (subset_closure hm), one_mul]

end HotSpots.Rectangles
