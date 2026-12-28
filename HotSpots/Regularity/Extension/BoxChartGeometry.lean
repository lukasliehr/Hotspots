import HotSpots.Regularity.Extension.FiniteBoxChartCover
import HotSpots.Regularity.Extension.RigidVolumeChart

/-! The usual local graph equation on full chart neighborhoods supplies the
finite box cover used in extension. No extension operators are assumptions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots
variable {n : ℕ} {ι : Type*} [Fintype ι] {D : Set (Space (n + 1))}

theorem chartBox_subset_full (b : Bool) {R : ℝ} (hR : 0 < R) :
    chartBox n b R ⊆ Rectangles.fullBox (n + 1) R := by
  cases b
  · exact Subset.rfl
  · intro x hx i
    exact ⟨lt_of_le_of_lt (by unfold Rectangles.halfLower; split_ifs <;> linarith) (hx i).1, (hx i).2⟩

def FiniteBoxChartCover.of_local_equations
    (T : ι → SmoothVolumeChart (n + 1)) (b : ι → Bool) (r R : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (hcover : closure D ⊆ ⋃ i, (T i).homeomorph.symm ⁻¹' Rectangles.fullBox (n + 1) (r i))
    (heq : ∀ i x, x ∈ Rectangles.fullBox (n + 1) (R i) →
      ((T i).homeomorph x ∈ D ↔ if b i then 0 < x (Fin.last n) else True)) :
    FiniteBoxChartCover ι n D where
  coordinate := T
  boundary := b
  innerRadius := r
  outerRadius := R
  radius_pos := hr
  radius_lt := hrR
  patch i := (T i).homeomorph.symm ⁻¹' Rectangles.fullBox (n + 1) (r i)
  patch_open i := (Rectangles.box_open _ _).preimage (T i).homeomorph.symm.continuous
  patch_bounded i := VolumePullback.preimage_bounded (T i).homeomorph.symm (Rectangles.box_bounded _ _)
  cover := hcover
  inside i x hx := by
    apply (heq i x (chartBox_subset_full (b i) ((hr i).trans (hrR i)) hx)).mpr
    cases hb : b i
    · trivial
    · have h : x ∈ Rectangles.halfBox n (R i) := by simpa [chartBox, hb] using hx
      exact ((Rectangles.halfBox_mem _ _ _).mp h).2.1
  patch_inside i x hx := by
    let y := (T i).homeomorph.symm x
    have hyr : y ∈ Rectangles.fullBox (n + 1) (r i) := hx.2
    have hyR : y ∈ Rectangles.fullBox (n + 1) (R i) :=
      Rectangles.box_subset (fun _ => neg_le_neg (hrR i).le) (fun _ => (hrR i).le) hyr
    have hyD : (T i).homeomorph y ∈ D := by simpa [y] using hx.1
    have hypos := (heq i y hyR).mp hyD
    change y ∈ chartBox n (b i) (r i)
    cases hb : b i
    · exact hyr
    · apply (Rectangles.halfBox_mem _ _ _).mpr
      exact ⟨fun j => hyr j.castSucc, ⟨by simpa [hb] using hypos, (hyr (Fin.last n)).2⟩⟩

end HotSpots
