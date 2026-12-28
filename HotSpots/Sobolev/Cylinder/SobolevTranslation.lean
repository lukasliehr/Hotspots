import HotSpots.Sobolev.Cylinder.WeakTranslation

/-! Translation is an isometry of the actual Sobolev graphs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Sobolev

variable {d : ℕ}

def translationAmbient (a : Space d) (K : Set (Space d)) :
    Ambient K →ₗᵢ[ℝ] Ambient (Translation.domain a K) :=
  LinearIsometry.withLpProdMap (p := 2)
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (fun x => x + a) (Translation.preserving a K))
    (Lp.compMeasurePreservingₗᵢ (E := Space d) (p := 2) ℝ (fun x => x + a) (Translation.preserving a K))

theorem translationAmbient_mem (a : Space d) (K : Set (Space d)) (u : graph K) :
    translationAmbient a K u.val ∈ graph (Translation.domain a K) := by
  apply (mem_graph_iff _).mpr
  exact ((hasH1Gradient u).translate a).congr
    (Lp.coeFn_compMeasurePreserving (scalarMap K u) (Translation.preserving a K)).symm
    (Lp.coeFn_compMeasurePreserving (gradientMap K u) (Translation.preserving a K)).symm

def translate (a : Space d) (K : Set (Space d)) :
    graph K →ₗᵢ[ℝ] graph (Translation.domain a K) where
  toFun u := ⟨translationAmbient a K u.val, translationAmbient_mem a K u⟩
  map_add' u v := Subtype.ext ((translationAmbient a K).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((translationAmbient a K).map_smul c u.val)
  norm_map' u := (translationAmbient a K).norm_map u.val

theorem translate_scalar (a : Space d) (K : Set (Space d)) (u : graph K) :
    scalarMap (Translation.domain a K) (translate a K u) =ᵐ[volume.restrict (Translation.domain a K)]
      (fun x => scalarMap K u (x + a)) :=
  Lp.coeFn_compMeasurePreserving (scalarMap K u) (Translation.preserving a K)

theorem translate_gradient (a : Space d) (K : Set (Space d)) (u : graph K) :
    gradientMap (Translation.domain a K) (translate a K u) =ᵐ[volume.restrict (Translation.domain a K)]
      (fun x => gradientMap K u (x + a)) :=
  Lp.coeFn_compMeasurePreserving (gradientMap K u) (Translation.preserving a K)

theorem translate_energy (a : Space d) (K : Set (Space d)) (u v : graph K) :
    energy (translate a K u) (translate a K v) = energy u v :=
  (Lp.compMeasurePreservingₗᵢ (E := Space d) (p := 2) ℝ (fun x => x + a)
    (Translation.preserving a K)).inner_map_map (gradientMap K u) (gradientMap K v)

theorem translate_scalar_inner (a : Space d) (K : Set (Space d)) (u v : graph K) :
    inner ℝ (scalarMap (Translation.domain a K) (translate a K u))
      (scalarMap (Translation.domain a K) (translate a K v)) =
      inner ℝ (scalarMap K u) (scalarMap K v) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (fun x => x + a)
    (Translation.preserving a K)).inner_map_map (scalarMap K u) (scalarMap K v)

def translateTo (a : Space d) (K U : Set (Space d)) (he : Translation.domain a K = U) :
    graph K →ₗᵢ[ℝ] graph U := he ▸ translate a K

theorem translateTo_scalar (a : Space d) (K U : Set (Space d)) (he : Translation.domain a K = U)
    (u : graph K) : scalarMap U (translateTo a K U he u) =ᵐ[volume.restrict U]
      (fun x => scalarMap K u (x + a)) := by
  subst U
  exact translate_scalar a K u

theorem translateTo_gradient (a : Space d) (K U : Set (Space d)) (he : Translation.domain a K = U)
    (u : graph K) : gradientMap U (translateTo a K U he u) =ᵐ[volume.restrict U]
      (fun x => gradientMap K u (x + a)) := by
  subst U
  exact translate_gradient a K u

end HotSpots.Sobolev
