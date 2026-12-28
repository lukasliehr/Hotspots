import HotSpots.Regularity.Extension.FiniteChartAssembly
import HotSpots.Regularity.Extension.BoxCompactFiniteExtension

/-! Finite covers by actual interior boxes and boundary half boxes in smooth
volume coordinates. Their local extension operators are constructed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots
variable {n m : ℕ} {ι : Type*} [Fintype ι]

def chartBox (n : ℕ) (boundary : Bool) (r : ℝ) : Set (Space (n + 1)) :=
  if boundary then Rectangles.halfBox n r else Rectangles.fullBox (n + 1) r

theorem chartBox_open (n : ℕ) (boundary : Bool) (r : ℝ) : IsOpen (chartBox n boundary r) := by
  cases boundary <;> exact Rectangles.box_open _ _

theorem chartBox_bounded (n : ℕ) (boundary : Bool) (r : ℝ) : Bornology.IsBounded (chartBox n boundary r) := by
  cases boundary <;> exact Rectangles.box_bounded _ _

theorem chartBox_subset {r R : ℝ} (boundary : Bool) (h : r ≤ R) :
    chartBox n boundary r ⊆ chartBox n boundary R := by
  cases boundary
  · exact Rectangles.box_subset (fun _ => neg_le_neg h) (fun _ => h)
  · exact Rectangles.box_subset (Rectangles.halfLower_antitone h) (fun _ => h)

theorem chartBox_extension {r R : ℝ} (boundary : Bool) (hr : 0 < r) (h : r < R) :
    Nonempty (WeakArray.CompactExtensionData (chartBox n boundary R) (chartBox n boundary r) m) := by
  cases boundary
  · exact Rectangles.fullBox_compact_extension h
  · exact Rectangles.halfBox_compact_extension hr h

structure FiniteBoxChartCover (ι : Type*) (n : ℕ) (D : Set (Space (n + 1))) where
  coordinate : ι → SmoothVolumeChart (n + 1)
  boundary : ι → Bool
  innerRadius : ι → ℝ
  outerRadius : ι → ℝ
  radius_pos : ∀ i, 0 < innerRadius i
  radius_lt : ∀ i, innerRadius i < outerRadius i
  patch : ι → Set (Space (n + 1))
  patch_open : ∀ i, IsOpen (patch i)
  patch_bounded : ∀ i, Bornology.IsBounded (patch i)
  cover : closure D ⊆ ⋃ i, patch i
  inside : ∀ i, chartBox n (boundary i) (outerRadius i) ⊆ (coordinate i).homeomorph ⁻¹' D
  patch_inside : ∀ i, D ∩ patch i ⊆ (coordinate i).homeomorph.symm ⁻¹' chartBox n (boundary i) (innerRadius i)

namespace FiniteBoxChartCover
variable {D : Set (Space (n + 1))} (C : FiniteBoxChartCover ι n D)

def outer (i : ι) := chartBox n (C.boundary i) (C.outerRadius i)
def inner (i : ι) := chartBox n (C.boundary i) (C.innerRadius i)

theorem inner_subset (i : ι) : C.inner i ⊆ C.outer i := chartBox_subset (C.boundary i) (C.radius_lt i).le

theorem local_extensions : Nonempty (∀ i, WeakArray.ChartExtensionData (C.outer i) (C.inner i) m (C.coordinate i)) := by
  have he (i : ι) : Nonempty (WeakArray.ChartExtensionData (C.outer i) (C.inner i) m (C.coordinate i)) := by
    obtain ⟨E⟩ := chartBox_extension (n := n) (m := m) (C.boundary i) (C.radius_pos i) (C.radius_lt i)
    exact E.local_chart (C.coordinate i) (chartBox_open _ _ _) (chartBox_bounded _ _ _)
      (chartBox_open _ _ _).measurableSet (C.inner_subset i)
  exact ⟨fun i => Classical.choice (he i)⟩

def Represents (u : WeakArray.ChartArrays C.outer m) (f : Space (n + 1) → ℝ) : Prop :=
  ∀ i, WeakArray.scalarMap (C.outer i) m (u i) =ᵐ[volume.restrict (C.outer i)]
    fun x => f ((C.coordinate i).homeomorph x)

theorem represents_on_patch (u : WeakArray.ChartArrays C.outer m) {f : Space (n + 1) → ℝ}
    (hf : C.Represents u f) (i : ι) :
    (fun x => WeakArray.scalarMap (C.outer i) m (u i) ((C.coordinate i).homeomorph.symm x))
      =ᵐ[volume.restrict (D ∩ C.patch i)] f := by
  have hs : D ∩ C.patch i ⊆ (C.coordinate i).homeomorph.symm ⁻¹' C.outer i :=
    (C.patch_inside i).trans (preimage_mono (C.inner_subset i))
  have he := ae_restrict_of_ae_restrict_of_subset hs ((C.coordinate i).symm.congr_ae (hf i))
  simpa only [SmoothVolumeChart.symm, Homeomorph.apply_symm_apply] using! he

end FiniteBoxChartCover
end HotSpots
