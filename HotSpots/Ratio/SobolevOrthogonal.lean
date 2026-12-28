import HotSpots.Ratio.WeakOrthogonalPullback
import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Orthogonal pullback as an isometry of the actual Sobolev graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Orthogonal

variable {d : ℕ} {α : Type*} [MeasurableSpace α]

def vectorL2 (S : Space d ≃ₗᵢ[ℝ] Space d) (μ : Measure α) :
    Lp (Space d) 2 μ →ₗᵢ[ℝ] Lp (Space d) 2 μ where
  toLinearMap := S.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 μ
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [S.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp f] with x hx
    change ‖S.toContinuousLinearEquiv.toContinuousLinearMap.compLp f x‖ ^ 2 = ‖f x‖ ^ 2
    rw [hx]
    exact congrArg (fun r : ℝ => r ^ 2) (S.norm_map (f x))

theorem vectorL2_ae (S : Space d ≃ₗᵢ[ℝ] Space d) (μ : Measure α) (f : Lp (Space d) 2 μ) :
    vectorL2 S μ f =ᵐ[μ] (fun x => S (f x)) :=
  S.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp f

end HotSpots.Orthogonal

namespace HotSpots.Sobolev

variable {d : ℕ}

def orthogonalAmbient (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) :
    Ambient K →ₗᵢ[ℝ] Ambient (S ⁻¹' K) :=
  LinearIsometry.withLpProdMap (p := 2)
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ S (Orthogonal.preserving S K))
    ((Orthogonal.vectorL2 S.symm (volume.restrict (S ⁻¹' K))).comp
      (Lp.compMeasurePreservingₗᵢ (E := Space d) (p := 2) ℝ S (Orthogonal.preserving S K)))

theorem orthogonalAmbient_scalar (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (u : Ambient K) :
    (orthogonalAmbient S K u).fst =ᵐ[volume.restrict (S ⁻¹' K)] (fun x => u.fst (S x)) :=
  Lp.coeFn_compMeasurePreserving u.fst (Orthogonal.preserving S K)

theorem orthogonalAmbient_gradient (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (u : Ambient K) :
    (orthogonalAmbient S K u).snd =ᵐ[volume.restrict (S ⁻¹' K)]
      (fun x => S.symm (u.snd (S x))) := by
  exact (Orthogonal.vectorL2_ae S.symm _ _).trans
    ((Lp.coeFn_compMeasurePreserving u.snd (Orthogonal.preserving S K)).fun_comp S.symm)

theorem orthogonalAmbient_mem (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (u : graph K) :
    orthogonalAmbient S K u.val ∈ graph (S ⁻¹' K) := by
  apply (mem_graph_iff _).mpr
  exact ((hasH1Gradient u).orthogonal_pullback S).congr
    (orthogonalAmbient_scalar S K u.val).symm (orthogonalAmbient_gradient S K u.val).symm

def orthogonal (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) :
    graph K →ₗᵢ[ℝ] graph (S ⁻¹' K) where
  toFun u := ⟨orthogonalAmbient S K u.val, orthogonalAmbient_mem S K u⟩
  map_add' u v := Subtype.ext ((orthogonalAmbient S K).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((orthogonalAmbient S K).map_smul c u.val)
  norm_map' u := (orthogonalAmbient S K).norm_map u.val

theorem orthogonal_scalar (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (u : graph K) :
    scalarMap (S ⁻¹' K) (orthogonal S K u) =ᵐ[volume.restrict (S ⁻¹' K)]
      (fun x => scalarMap K u (S x)) := orthogonalAmbient_scalar S K u.val

theorem orthogonal_gradient (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (u : graph K) :
    gradientMap (S ⁻¹' K) (orthogonal S K u) =ᵐ[volume.restrict (S ⁻¹' K)]
      (fun x => S.symm (gradientMap K u (S x))) := orthogonalAmbient_gradient S K u.val

theorem orthogonal_energy (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (u v : graph K) :
    energy (orthogonal S K u) (orthogonal S K v) = energy u v :=
  ((Orthogonal.vectorL2 S.symm (volume.restrict (S ⁻¹' K))).comp
    (Lp.compMeasurePreservingₗᵢ (E := Space d) (p := 2) ℝ S (Orthogonal.preserving S K))).inner_map_map
      (gradientMap K u) (gradientMap K v)

theorem orthogonal_scalar_inner (S : Space d ≃ₗᵢ[ℝ] Space d) (K : Set (Space d)) (u v : graph K) :
    inner ℝ (scalarMap (S ⁻¹' K) (orthogonal S K u)) (scalarMap (S ⁻¹' K) (orthogonal S K v)) =
      inner ℝ (scalarMap K u) (scalarMap K v) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ S (Orthogonal.preserving S K)).inner_map_map _ _

def orthogonalTo (S : Space d ≃ₗᵢ[ℝ] Space d) (K U : Set (Space d)) (he : S ⁻¹' K = U) :
    graph K →ₗᵢ[ℝ] graph U := he ▸ orthogonal S K

theorem orthogonalTo_scalar (S : Space d ≃ₗᵢ[ℝ] Space d) (K U : Set (Space d)) (he : S ⁻¹' K = U)
    (u : graph K) : scalarMap U (orthogonalTo S K U he u) =ᵐ[volume.restrict U]
      (fun x => scalarMap K u (S x)) := by
  subst U
  exact orthogonal_scalar S K u

theorem orthogonalTo_gradient (S : Space d ≃ₗᵢ[ℝ] Space d) (K U : Set (Space d)) (he : S ⁻¹' K = U)
    (u : graph K) : gradientMap U (orthogonalTo S K U he u) =ᵐ[volume.restrict U]
      (fun x => S.symm (gradientMap K u (S x))) := by
  subst U
  exact orthogonal_gradient S K u

theorem orthogonalTo_energy (S : Space d ≃ₗᵢ[ℝ] Space d) (K U : Set (Space d)) (he : S ⁻¹' K = U)
    (u v : graph K) : energy (orthogonalTo S K U he u) (orthogonalTo S K U he v) = energy u v := by
  subst U
  exact orthogonal_energy S K u v

theorem orthogonalTo_scalar_inner (S : Space d ≃ₗᵢ[ℝ] Space d) (K U : Set (Space d)) (he : S ⁻¹' K = U)
    (u v : graph K) :
    inner ℝ (scalarMap U (orthogonalTo S K U he u)) (scalarMap U (orthogonalTo S K U he v)) =
      inner ℝ (scalarMap K u) (scalarMap K v) := by
  subst U
  exact orthogonal_scalar_inner S K u v

end HotSpots.Sobolev
