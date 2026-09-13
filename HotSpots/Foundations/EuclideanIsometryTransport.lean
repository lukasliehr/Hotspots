import HotSpots.Foundations.SobolevOrthogonal
import HotSpots.Foundations.EigenfunctionBridge
import HotSpots.Foundations.BarrelCoordinateHilbert

/-! Transport of the exact final-statement predicates by Euclidean isometries. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.IsometryTransport

variable {d : ℕ}

private theorem symm_preimage_preimage (S : Space d ≃ₗᵢ[ℝ] Space d)
    (K : Set (Space d)) : S.symm ⁻¹' (S ⁻¹' K) = K := by
  ext x
  simp

theorem hasH1Gradient_pullback_iff (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d} :
    HasH1Gradient (S ⁻¹' K) (fun x => f (S x)) (fun x => S.symm (G (S x))) ↔
      HasH1Gradient K f G := by
  constructor
  · intro h
    have h' := h.orthogonal_pullback S.symm
    simpa only [symm_preimage_preimage, LinearIsometryEquiv.symm_symm,
      S.symm_apply_apply, S.apply_symm_apply] using h'
  · intro h
    exact h.orthogonal_pullback S

theorem isNeumannEigenfunction_pullback
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} {μ : ℝ}
    {f : Space d → ℝ} (hf : IsNeumannEigenfunction K μ f) :
    IsNeumannEigenfunction (S ⁻¹' K) μ (fun x => f (S x)) := by
  obtain ⟨hpos, G, hG, hweak⟩ := hf
  refine ⟨?_, fun x => S.symm (G (S x)), hG.orthogonal_pullback S, ?_⟩
  · rw [Orthogonal.integral S K (fun y => (f y) ^ 2)]
    exact hpos
  · intro v Dv hv
    let v₀ : Space d → ℝ := fun y => v (S.symm y)
    let Dv₀ : Space d → Space d := fun y => S (Dv (S.symm y))
    have hv₀ : HasH1Gradient K v₀ Dv₀ := by
      have h := hv.orthogonal_pullback S.symm
      simpa only [v₀, Dv₀, symm_preimage_preimage,
        LinearIsometryEquiv.symm_symm, S.apply_symm_apply,
        S.symm_apply_apply] using h
    have he := hweak v₀ Dv₀ hv₀
    calc
      (∫ x in S ⁻¹' K, inner ℝ (S.symm (G (S x))) (Dv x)) =
          ∫ x in S ⁻¹' K, inner ℝ (G (S x)) (S (Dv x)) := by
            apply integral_congr_ae
            exact Eventually.of_forall fun x => Orthogonal.inverse_inner S (G (S x)) (Dv x)
      _ = ∫ y in K, inner ℝ (G y) (Dv₀ y) := by
        simpa only [Dv₀, S.symm_apply_apply] using
          Orthogonal.integral S K (fun y => inner ℝ (G y) (Dv₀ y))
      _ = μ * ∫ y in K, f y * v₀ y := he
      _ = μ * ∫ x in S ⁻¹' K, f (S x) * v x := by
        congr 1
        symm
        simpa only [v₀, S.symm_apply_apply] using
          Orthogonal.integral S K (fun y => f y * v₀ y)

theorem isNeumannEigenfunction_pullback_iff
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} {μ : ℝ}
    {f : Space d → ℝ} :
    IsNeumannEigenfunction (S ⁻¹' K) μ (fun x => f (S x)) ↔
      IsNeumannEigenfunction K μ f := by
  constructor
  · intro h
    have h' := isNeumannEigenfunction_pullback S.symm h
    simpa only [symm_preimage_preimage, LinearIsometryEquiv.symm_symm,
      S.symm_apply_apply, S.apply_symm_apply] using h'
  · exact isNeumannEigenfunction_pullback S

theorem isFirstNeumannEigenfunction_pullback
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} {μ : ℝ}
    {f : Space d → ℝ} (hf : IsFirstNeumannEigenfunction K μ f) :
    IsFirstNeumannEigenfunction (S ⁻¹' K) μ (fun x => f (S x)) := by
  refine ⟨hf.1, isNeumannEigenfunction_pullback S hf.2.1, ?_⟩
  intro ν v hν hv
  let v₀ : Space d → ℝ := fun y => v (S.symm y)
  have hv₀ : IsNeumannEigenfunction K ν v₀ := by
    apply (isNeumannEigenfunction_pullback_iff (S := S) (K := K) (f := v₀)).mp
    simpa only [v₀, S.symm_apply_apply] using hv
  exact hf.2.2 ν v₀ hν hv₀

theorem isFirstNeumannEigenfunction_pullback_iff
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} {μ : ℝ}
    {f : Space d → ℝ} :
    IsFirstNeumannEigenfunction (S ⁻¹' K) μ (fun x => f (S x)) ↔
      IsFirstNeumannEigenfunction K μ f := by
  constructor
  · intro h
    have h' := isFirstNeumannEigenfunction_pullback S.symm h
    simpa only [symm_preimage_preimage, LinearIsometryEquiv.symm_symm,
      S.symm_apply_apply, S.apply_symm_apply] using h'
  · exact isFirstNeumannEigenfunction_pullback S

theorem isSimpleFirstNeumannEigenfunction_pullback
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} {μ : ℝ}
    {f : Space d → ℝ} (hf : IsSimpleFirstNeumannEigenfunction K μ f) :
    IsSimpleFirstNeumannEigenfunction (S ⁻¹' K) μ (fun x => f (S x)) := by
  refine ⟨isFirstNeumannEigenfunction_pullback S hf.1, ?_⟩
  intro v hv
  let v₀ : Space d → ℝ := fun y => v (S.symm y)
  have hv₀ : IsNeumannEigenfunction K μ v₀ := by
    apply (isNeumannEigenfunction_pullback_iff (S := S) (K := K) (f := v₀)).mp
    simpa only [v₀, S.symm_apply_apply] using hv
  obtain ⟨c, hc⟩ := hf.2 v₀ hv₀
  refine ⟨c, ?_⟩
  filter_upwards [Orthogonal.congr_ae S hc] with x hx
  simpa only [v₀, S.symm_apply_apply] using hx

theorem isSimpleFirstNeumannEigenfunction_pullback_iff
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} {μ : ℝ}
    {f : Space d → ℝ} :
    IsSimpleFirstNeumannEigenfunction (S ⁻¹' K) μ (fun x => f (S x)) ↔
      IsSimpleFirstNeumannEigenfunction K μ f := by
  constructor
  · intro h
    have h' := isSimpleFirstNeumannEigenfunction_pullback S.symm h
    simpa only [symm_preimage_preimage, LinearIsometryEquiv.symm_symm,
      S.symm_apply_apply, S.apply_symm_apply] using h'
  · exact isSimpleFirstNeumannEigenfunction_pullback S

theorem boundedConvexDomain_pullback
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)}
    (hK : IsBoundedConvexDomain K) : IsBoundedConvexDomain (S ⁻¹' K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hK.1
    exact ⟨S.symm x, by simpa⟩
  · exact S.toHomeomorph.isOpen_preimage.mpr hK.2.1
  · have hb := S.symm.lipschitz.isBounded_image hK.2.2.1
    have he : S ⁻¹' K = S.symm '' K := by
      ext x
      constructor
      · intro hx
        exact ⟨S x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        simpa
    rwa [he]
  · exact hK.2.2.2.linear_preimage S.toLinearMap

theorem boundedConvexDomain_pullback_iff
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} :
    IsBoundedConvexDomain (S ⁻¹' K) ↔ IsBoundedConvexDomain K := by
  constructor
  · intro h
    have h' := boundedConvexDomain_pullback S.symm h
    simpa only [symm_preimage_preimage] using h'
  · exact boundedConvexDomain_pullback S

theorem continuousOn_closure_pullback
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)}
    {f : Space d → ℝ} (hf : ContinuousOn f (closure K)) :
    ContinuousOn (fun x => f (S x)) (closure (S ⁻¹' K)) := by
  have he : closure (S ⁻¹' K) = S ⁻¹' closure K := by
    change closure (S.toHomeomorph ⁻¹' K) = S.toHomeomorph ⁻¹' closure K
    exact (S.toHomeomorph.preimage_closure K).symm
  rw [he]
  exact hf.comp S.continuous.continuousOn fun _ hx => hx

theorem continuousOn_closure_pullback_iff
    (S : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)}
    {f : Space d → ℝ} :
    ContinuousOn (fun x => f (S x)) (closure (S ⁻¹' K)) ↔
      ContinuousOn f (closure K) := by
  constructor
  · intro h
    have h' := continuousOn_closure_pullback S.symm h
    simpa only [symm_preimage_preimage, LinearIsometryEquiv.symm_symm,
      S.symm_apply_apply, S.apply_symm_apply] using h'
  · exact continuousOn_closure_pullback S

private theorem value_image_preimage (S : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (Space d)) (f : Space d → ℝ) :
    (fun x => f (S x)) '' (S ⁻¹' A) = f '' A := by
  rw [← Set.image_image, image_preimage_eq _ S.surjective]

theorem maxOn_closure_pullback (S : Space d ≃ₗᵢ[ℝ] Space d)
    (K : Set (Space d)) (f : Space d → ℝ) :
    maxOn (closure (S ⁻¹' K)) (fun x => f (S x)) = maxOn (closure K) f := by
  unfold maxOn
  have he : closure (S ⁻¹' K) = S ⁻¹' closure K := by
    change closure (S.toHomeomorph ⁻¹' K) = S.toHomeomorph ⁻¹' closure K
    exact (S.toHomeomorph.preimage_closure K).symm
  rw [he, value_image_preimage]

theorem maxOn_frontier_pullback (S : Space d ≃ₗᵢ[ℝ] Space d)
    (K : Set (Space d)) (f : Space d → ℝ) :
    maxOn (frontier (S ⁻¹' K)) (fun x => f (S x)) = maxOn (frontier K) f := by
  unfold maxOn
  have he : frontier (S ⁻¹' K) = S ⁻¹' frontier K := by
    change frontier (S.toHomeomorph ⁻¹' K) = S.toHomeomorph ⁻¹' frontier K
    exact (S.toHomeomorph.preimage_frontier K).symm
  rw [he, value_image_preimage]

theorem HS_pullback (S : Space d ≃ₗᵢ[ℝ] Space d)
    (K : Set (Space d)) (f : Space d → ℝ) :
    HS (S ⁻¹' K) (fun x => f (S x)) = HS K f := by
  rw [HS, HS, maxOn_closure_pullback, maxOn_frontier_pullback]

private theorem image_eq_symm_preimage (S : Space d ≃ₗᵢ[ℝ] Space d)
    (K : Set (Space d)) : S '' K = S.symm ⁻¹' K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa
  · intro hx
    exact ⟨S.symm x, hx, by simp⟩

/-- Image-form statement matching `D' = L(D)`, `f' = f ∘ L⁻¹`, and
`G' = L ∘ G ∘ L⁻¹` from the proof supplement. -/
theorem hasH1Gradient_image_iff (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d} :
    HasH1Gradient (S '' K) (fun x => f (S.symm x))
        (fun x => S (G (S.symm x))) ↔ HasH1Gradient K f G := by
  rw [image_eq_symm_preimage]
  simpa only [LinearIsometryEquiv.symm_symm] using
    (hasH1Gradient_pullback_iff (S := S.symm) (K := K) (f := f) (G := G))

theorem isNeumannEigenfunction_image_iff (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} {μ : ℝ} {f : Space d → ℝ} :
    IsNeumannEigenfunction (S '' K) μ (fun x => f (S.symm x)) ↔
      IsNeumannEigenfunction K μ f := by
  rw [image_eq_symm_preimage]
  simpa only using
    (isNeumannEigenfunction_pullback_iff (S := S.symm) (K := K) (μ := μ) (f := f))

theorem isFirstNeumannEigenfunction_image_iff (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} {μ : ℝ} {f : Space d → ℝ} :
    IsFirstNeumannEigenfunction (S '' K) μ (fun x => f (S.symm x)) ↔
      IsFirstNeumannEigenfunction K μ f := by
  rw [image_eq_symm_preimage]
  simpa only using
    (isFirstNeumannEigenfunction_pullback_iff (S := S.symm) (K := K) (μ := μ) (f := f))

theorem isSimpleFirstNeumannEigenfunction_image_iff
    (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} {μ : ℝ} {f : Space d → ℝ} :
    IsSimpleFirstNeumannEigenfunction (S '' K) μ (fun x => f (S.symm x)) ↔
      IsSimpleFirstNeumannEigenfunction K μ f := by
  rw [image_eq_symm_preimage]
  simpa only using
    (isSimpleFirstNeumannEigenfunction_pullback_iff
      (S := S.symm) (K := K) (μ := μ) (f := f))

theorem boundedConvexDomain_image_iff (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} :
    IsBoundedConvexDomain (S '' K) ↔ IsBoundedConvexDomain K := by
  rw [image_eq_symm_preimage]
  simpa only using (boundedConvexDomain_pullback_iff (S := S.symm) (K := K))

theorem continuousOn_closure_image_iff (S : Space d ≃ₗᵢ[ℝ] Space d)
    {K : Set (Space d)} {f : Space d → ℝ} :
    ContinuousOn (fun x => f (S.symm x)) (closure (S '' K)) ↔
      ContinuousOn f (closure K) := by
  rw [image_eq_symm_preimage]
  simpa only using
    (continuousOn_closure_pullback_iff (S := S.symm) (K := K) (f := f))

theorem HS_image (S : Space d ≃ₗᵢ[ℝ] Space d)
    (K : Set (Space d)) (f : Space d → ℝ) :
    HS (S '' K) (fun x => f (S.symm x)) = HS K f := by
  rw [image_eq_symm_preimage]
  simpa only using HS_pullback S.symm K f

/-- The standard coordinate concatenation is itself a surjective linear
isometry; its inverse is the Euclidean block-coordinate map used by barrels. -/
def coordinateConcatenation (k p : ℕ) :
    WithLp 2 (Space k × Space p) ≃ₗᵢ[ℝ] Space (k + p) :=
  (Barrel.blockIsometry k p).symm

theorem coordinateConcatenation_surjective (k p : ℕ) :
    Function.Surjective (coordinateConcatenation k p) :=
  (coordinateConcatenation k p).surjective

theorem coordinateConcatenation_inverse (k p : ℕ) (z : Space (k + p)) :
    WithLp.ofLp ((coordinateConcatenation k p).symm z) =
      Barrel.coordinates k p z := rfl

theorem coordinateConcatenation_volume_preserving (k p : ℕ) :
    MeasurePreserving (Barrel.coordinates k p).symm volume volume :=
  Barrel.coordinates_symm_preserving k p

theorem coordinateDecomposition_volume_preserving (k p : ℕ) :
    MeasurePreserving (Barrel.coordinates k p) volume volume :=
  Barrel.coordinates_preserving k p

theorem coordinateConcatenation_preserves_euclidean_inner
    (k p : ℕ) (z w : WithLp 2 (Space k × Space p)) :
    inner ℝ (coordinateConcatenation k p z) (coordinateConcatenation k p w) =
      inner ℝ z w :=
  (coordinateConcatenation k p).inner_map_map z w

end HotSpots.IsometryTransport
