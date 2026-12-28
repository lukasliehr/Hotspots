import HotSpots.Ratio.SobolevOrthogonal
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! Orthogonal transport of actual weighted graphs. The base-domain
identity and exact weighted change of measure are explicit premises;
cylinder reflection supplies both from its geometry and density symmetry. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K U : Set (Space d)} (S : Space d ≃ₗᵢ[ℝ] Space d)
  (W : Weight K) (V : Weight U) (he : S ⁻¹' K = U) (hp : MeasurePreserving S V.measure W.measure)

def orthogonalAmbient : Ambient W →ₗᵢ[ℝ] Ambient V :=
  LinearIsometry.withLpProdMap (p := 2)
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ S hp)
    ((Orthogonal.vectorL2 S.symm V.measure).comp
      (Lp.compMeasurePreservingₗᵢ (E := Space d) (p := 2) ℝ S hp))

theorem orthogonalAmbient_scalar (u : Ambient W) :
    (orthogonalAmbient S W V hp u).fst =ᵐ[V.measure] (fun x => u.fst (S x)) :=
  Lp.coeFn_compMeasurePreserving u.fst hp

theorem orthogonalAmbient_gradient (u : Ambient W) :
    (orthogonalAmbient S W V hp u).snd =ᵐ[V.measure] (fun x => S.symm (u.snd (S x))) :=
  (Orthogonal.vectorL2_ae S.symm _ _).trans ((Lp.coeFn_compMeasurePreserving u.snd hp).fun_comp S.symm)

include he in
theorem orthogonalAmbient_mem (u : graph W) : orthogonalAmbient S W V hp u.val ∈ graph V := by
  apply (mem_graph_iff _ _).mpr
  have h := (hasH1Gradient W u).orthogonal_pullback S
  rw [he] at h
  exact h.congr (V.base_absolutelyContinuous.ae_eq (orthogonalAmbient_scalar S W V hp u.val)).symm
    (V.base_absolutelyContinuous.ae_eq (orthogonalAmbient_gradient S W V hp u.val)).symm

def orthogonal : graph W →ₗᵢ[ℝ] graph V where
  toFun u := ⟨orthogonalAmbient S W V hp u.val, orthogonalAmbient_mem S W V he hp u⟩
  map_add' u v := Subtype.ext ((orthogonalAmbient S W V hp).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((orthogonalAmbient S W V hp).map_smul c u.val)
  norm_map' u := (orthogonalAmbient S W V hp).norm_map u.val

theorem orthogonal_scalar (u : graph W) :
    scalarMap V (orthogonal S W V he hp u) =ᵐ[V.measure] (fun x => scalarMap W u (S x)) :=
  orthogonalAmbient_scalar S W V hp u.val

theorem orthogonal_gradient (u : graph W) :
    gradientMap V (orthogonal S W V he hp u) =ᵐ[V.measure] (fun x => S.symm (gradientMap W u (S x))) :=
  orthogonalAmbient_gradient S W V hp u.val

theorem orthogonal_energy (u v : graph W) :
    energy V (orthogonal S W V he hp u) (orthogonal S W V he hp v) = energy W u v :=
  ((Orthogonal.vectorL2 S.symm V.measure).comp
    (Lp.compMeasurePreservingₗᵢ (E := Space d) (p := 2) ℝ S hp)).inner_map_map _ _

theorem orthogonal_scalar_inner (u v : graph W) :
    inner ℝ (scalarMap V (orthogonal S W V he hp u)) (scalarMap V (orthogonal S W V he hp v)) =
      inner ℝ (scalarMap W u) (scalarMap W v) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ S hp).inner_map_map _ _

end HotSpots.WeightedSobolev
