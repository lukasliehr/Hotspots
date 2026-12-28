import HotSpots.Regularity.Extension.SmoothVolumeChart
import HotSpots.Regularity.DifferenceQuotients.LocalSmoothCoefficient
import HotSpots.Regularity.DifferenceQuotients.CoordinateBoxes

/-! Translations, orthogonal coordinates and localized graph shears are actual
smooth volume charts. Localization preserves the original graph on a box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots.SmoothVolumeChart
variable {d n : ℕ}

def translate (a : Space d) : SmoothVolumeChart d :=
  ⟨Homeomorph.addRight a, contDiff_id.add contDiff_const,
    contDiff_id.sub contDiff_const, measurePreserving_add_right volume a,
    measurePreserving_sub_right volume a⟩

def orthogonal (L : Space d ≃ₗᵢ[ℝ] Space d) : SmoothVolumeChart d :=
  ⟨L.toHomeomorph, L.toContinuousLinearEquiv.contDiff,
    L.symm.toContinuousLinearEquiv.contDiff, L.measurePreserving, L.symm.measurePreserving⟩

def rigidGraph {γ : Space n → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (L : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1)) (a : Space (n + 1)) :
    SmoothVolumeChart (n + 1) := (graphShear hγ).trans ((orthogonal L).trans (translate a))

theorem rigidGraph_apply {γ : Space n → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (L : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1)) (a x : Space (n + 1)) :
    (rigidGraph hγ L a).homeomorph x = L (GraphShear.map γ x) + a := rfl

theorem local_graph_chart {γ : Space n → ℝ} {U : Set (Space n)} {R : ℝ}
    (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hRU : closure (Rectangles.fullBox n R) ⊆ U) (hγ : ContDiffOn ℝ ∞ γ U)
    (L : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1)) (a : Space (n + 1)) :
    ∃ T : SmoothVolumeChart (n + 1), ∀ x ∈ Rectangles.fullBox (n + 1) R,
      T.homeomorph x = L (GraphShear.map γ x) + a := by
  obtain ⟨F, hF, _, he⟩ := Mollification.exists_smooth_extension hU hbU
    (Rectangles.box_bounded _ _).isCompact_closure hRU hγ
  refine ⟨rigidGraph hF L a, ?_⟩
  intro x hx
  rw [rigidGraph_apply]
  congr 2
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [GraphShear.map_last, GraphShear.map_last]
    congr 1
    apply he
    apply subset_closure
    intro j
    simpa only [LastCoordinates.coordinate_init] using hx j.castSucc
  · rw [GraphShear.map_init, GraphShear.map_init]

end HotSpots.SmoothVolumeChart
