import HotSpots.Regularity.Elliptic.InwardImplicitGraph
import HotSpots.Regularity.Elliptic.SmoothGermExtension
import HotSpots.Regularity.Extension.RigidVolumeChart

/-! Actual volume-preserving smooth graph charts for a regular sublevel,
with its interior exactly the positive half box. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots
open NormalCoordinates
variable {n : ℕ}

theorem regular_sublevel_chart {q : Space (n + 1) → ℝ} (hq : ContDiff ℝ ∞ q)
    (x : Space (n + 1)) (hg : gradient q x ≠ 0) :
    ∃ T : SmoothVolumeChart (n + 1), T.homeomorph 0 = x ∧
      ∃ R : ℝ, 0 < R ∧ ∀ y ∈ Rectangles.fullBox (n + 1) R,
        q (T.homeomorph y) < q x ↔ 0 < y (Fin.last n) := by
  obtain ⟨γ, hγ0, ⟨O, ho, h0, hγ⟩, hside⟩ := inward_implicit_graph hq x hg
  obtain ⟨g, hgsm, he⟩ := Mollification.exists_smooth_germ_extension ho h0 hγ
  have hg0 : g 0 = 0 := he.self_of_nhds.trans hγ0
  have hsideg : ∀ᶠ p : Space n × ℝ in 𝓝 0,
      q (inwardFrame (gradient q x) (swapPoint n p) + x) < q x ↔ g p.1 < p.2 := by
    filter_upwards [hside, (continuous_fst.tendsto (0 : Space n × ℝ)).eventually he] with p hp heq
    rwa [← heq] at hp
  let T := SmoothVolumeChart.rigidGraph hgsm (inwardFrame (gradient q x)) x
  let H : Space (n + 1) → Space n × ℝ := fun y =>
    ((LastCoordinates.coordinate n y).2, y (Fin.last n) + g (LastCoordinates.coordinate n y).2)
  have hcH : Continuous H :=
    ((LastCoordinates.coordinate n).continuous.snd).prodMk
      (((LastCoordinates.coordinate n).continuous.fst).add
        (hgsm.continuous.comp (LastCoordinates.coordinate n).continuous.snd))
  have hH0 : H 0 = 0 := by simp [H, hg0]
  have htH : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [hH0] using hcH.tendsto 0
  have heH (y : Space (n + 1)) : swapPoint n (H y) = GraphShear.map g y := rfl
  have hT0 : T.homeomorph 0 = x := by
    change inwardFrame (gradient q x) (GraphShear.map g 0) + x = x
    have hmap : GraphShear.map g (0 : Space (n + 1)) = 0 := by simp [GraphShear.map, GraphShear.productMap, hg0]
    rw [hmap, map_zero, zero_add]
  have hgeom : ∀ᶠ y : Space (n + 1) in 𝓝 0, q (T.homeomorph y) < q x ↔ 0 < y (Fin.last n) := by
    filter_upwards [htH.eventually hsideg] with y hy
    rw [heH] at hy
    change q (T.homeomorph y) < q x ↔ g (LastCoordinates.coordinate n y).2 <
      y (Fin.last n) + g (LastCoordinates.coordinate n y).2 at hy
    exact hy.trans (by constructor <;> intro h <;> linarith)
  obtain ⟨R, hR, hbox⟩ := Rectangles.exists_fullBox_subset hgeom
  exact ⟨T, hT0, R, hR, fun y hy => hbox hy⟩

end HotSpots
