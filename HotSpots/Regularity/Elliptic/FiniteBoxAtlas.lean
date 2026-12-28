import HotSpots.Regularity.Extension.BoxChartGeometry
import HotSpots.Regularity.Elliptic.SmallCoordinateBox

/-! A finite atlas with full chart equations and a reserved radius between
the PDE region, the regularity region, and the covering patch. -/
noncomputable section
set_option autoImplicit false
open Set Filter

namespace HotSpots
variable {n : ℕ} {D : Set (Space (n + 1))}

structure LocalBoxChart (D : Set (Space (n + 1))) (x : Space (n + 1)) where
  coordinate : SmoothVolumeChart (n + 1)
  boundary : Bool
  radius : ℝ
  radius_pos : 0 < radius
  center : coordinate.homeomorph 0 = x
  equation : ∀ y ∈ Rectangles.fullBox (n + 1) radius,
    coordinate.homeomorph y ∈ D ↔ if boundary then 0 < y (Fin.last n) else True

def LocalBoxChart.patch {x : Space (n + 1)} (T : LocalBoxChart D x) : Set (Space (n + 1)) :=
  T.coordinate.homeomorph.symm ⁻¹' Rectangles.fullBox (n + 1) (T.radius / 4)

theorem LocalBoxChart.patch_open {x : Space (n + 1)} (T : LocalBoxChart D x) : IsOpen T.patch :=
  (Rectangles.box_open _ _).preimage T.coordinate.homeomorph.symm.continuous

theorem LocalBoxChart.center_mem_patch {x : Space (n + 1)} (T : LocalBoxChart D x) : x ∈ T.patch := by
  change T.coordinate.homeomorph.symm x ∈ Rectangles.fullBox (n + 1) (T.radius / 4)
  have he : T.coordinate.homeomorph.symm x = 0 := by
    calc
      T.coordinate.homeomorph.symm x = T.coordinate.homeomorph.symm (T.coordinate.homeomorph 0) :=
        congrArg T.coordinate.homeomorph.symm T.center.symm
      _ = 0 := T.coordinate.homeomorph.symm_apply_apply 0
  rw [he]
  exact Rectangles.zero_mem_fullBox (div_pos T.radius_pos (by norm_num))

structure FiniteBoxAtlas (ι : Type*) (n : ℕ) (D : Set (Space (n + 1))) where
  coordinate : ι → SmoothVolumeChart (n + 1)
  boundary : ι → Bool
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i
  equation : ∀ i y, y ∈ Rectangles.fullBox (n + 1) (radius i) →
    ((coordinate i).homeomorph y ∈ D ↔ if boundary i then 0 < y (Fin.last n) else True)
  cover : closure D ⊆ ⋃ i, (coordinate i).homeomorph.symm ⁻¹' Rectangles.fullBox (n + 1) (radius i / 4)

namespace FiniteBoxAtlas
variable {ι : Type*} [Fintype ι] (C : FiniteBoxAtlas ι n D)

def extensionCover : FiniteBoxChartCover ι n D :=
  FiniteBoxChartCover.of_local_equations C.coordinate C.boundary
    (fun i => C.radius i / 4) (fun i => C.radius i / 2)
    (fun i => div_pos (C.radius_pos i) (by norm_num))
    (fun i => by linarith [C.radius_pos i]) C.cover
    (fun i y hy => C.equation i y
      (Rectangles.box_subset (fun _ => by linarith [C.radius_pos i])
        (fun _ => by linarith [C.radius_pos i]) hy))

end FiniteBoxAtlas

theorem exists_finite_box_atlas (hc : IsCompact (closure D))
    (hl : ∀ x ∈ closure D, Nonempty (LocalBoxChart D x)) :
    ∃ k : ℕ, Nonempty (FiniteBoxAtlas (Fin k) n D) := by
  classical
  let T : ∀ x : closure D, LocalBoxChart D x.val := fun x => Classical.choice (hl x.val x.property)
  have hcover : closure D ⊆ ⋃ x : closure D, (T x).patch := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, (T ⟨x, hx⟩).center_mem_patch⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun x : closure D => (T x).patch)
    (fun x => (T x).patch_open) hcover
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, ⟨{
    coordinate := fun i => (T (e i).val).coordinate
    boundary := fun i => (T (e i).val).boundary
    radius := fun i => (T (e i).val).radius
    radius_pos := fun i => (T (e i).val).radius_pos
    equation := fun i => (T (e i).val).equation
    cover := ?_ }⟩⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his, hm⟩ := mem_iUnion.mp hi
  refine mem_iUnion.mpr ⟨e.symm ⟨i, his⟩, ?_⟩
  change x ∈ (T (e (e.symm ⟨i, his⟩)).val).patch
  rw [e.apply_symm_apply]
  exact hm

end HotSpots
