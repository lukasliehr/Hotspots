import HotSpots.Sobolev.WeakGradient.ZeroGradient

/-! The real coordinate of the original one-dimensional Euclidean space.
The change of coordinates preserves volume, including restricted measures.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

def coordinate : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

abbrev point : ℝ ≃L[ℝ] Space 1 := coordinate.symm

@[simp] theorem coordinate_apply (x : Space 1) : coordinate x = x 0 := rfl

@[simp] theorem point_apply (t : ℝ) (i : Fin 1) : point t i = t := rfl

@[simp] theorem coordinate_point (t : ℝ) : coordinate (point t) = t :=
  coordinate.apply_symm_apply t

@[simp] theorem point_coordinate (x : Space 1) : point (coordinate x) = x :=
  coordinate.symm_apply_apply x

theorem inner_eq (x y : Space 1) : inner ℝ x y = coordinate x * coordinate y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem norm_coordinate (x : Space 1) : ‖coordinate x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq (x := x), inner_eq]
  simp [Real.norm_eq_abs, pow_two]

@[simp] theorem norm_point (t : ℝ) : ‖point t‖ = ‖t‖ := by
  rw [← norm_coordinate, coordinate_point]

theorem coordinate_preserving : MeasurePreserving coordinate volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 1))

theorem point_preserving : MeasurePreserving point volume volume := by
  have h := coordinate.toHomeomorph.toMeasurableEquiv.measurePreserving_symm volume
  change MeasurePreserving point (Measure.map coordinate volume) volume at h
  rwa [coordinate_preserving.map_eq] at h

theorem coordinate_restrict (K : Set ℝ) :
    MeasurePreserving coordinate (volume.restrict (coordinate ⁻¹' K)) (volume.restrict K) := by
  refine ⟨coordinate.continuous.measurable, ?_⟩
  have h := coordinate.toHomeomorph.toMeasurableEquiv.restrict_map volume K
  change (Measure.map coordinate volume).restrict K =
    Measure.map coordinate (volume.restrict (coordinate ⁻¹' K)) at h
  rw [← h, coordinate_preserving.map_eq]

theorem integral_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set ℝ) (f : ℝ → E) :
    (∫ x in coordinate ⁻¹' K, f (coordinate x)) = ∫ t in K, f t :=
  (coordinate_restrict K).integral_comp coordinate.toHomeomorph.measurableEmbedding f

theorem point_restrict (K : Set ℝ) :
    MeasurePreserving point (volume.restrict K) (volume.restrict (coordinate ⁻¹' K)) := by
  have h := coordinate.toHomeomorph.toMeasurableEquiv.measurePreserving_symm
    (volume.restrict (coordinate ⁻¹' K))
  change MeasurePreserving point
    (Measure.map coordinate (volume.restrict (coordinate ⁻¹' K))) _ at h
  rwa [(coordinate_restrict K).map_eq] at h

theorem norm_pullback {E : Type*} [NormedAddCommGroup E] (K : Set ℝ)
    (f : Lp E 2 (volume.restrict (coordinate ⁻¹' K))) :
    ‖((Lp.memLp f).comp_measurePreserving (point_restrict K)).toLp (f ∘ point)‖ = ‖f‖ := by
  rw [Lp.norm_toLp, eLpNorm_comp_measurePreserving (Lp.memLp f).1 (point_restrict K), Lp.norm_def]

theorem coordinate_comp_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → Space 1} (hg : MemLp g 2 μ) : MemLp (coordinate ∘ g) 2 μ :=
  coordinate.toContinuousLinearMap.comp_memLp' hg

theorem norm_coordinate_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → Space 1} (hg : MemLp g 2 μ) :
    ‖(coordinate_comp_memLp hg).toLp (coordinate ∘ g)‖ = ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (Eventually.of_forall fun x => norm_coordinate (g x))

theorem memLp_coordinate {E : Type*} [NormedAddCommGroup E] {K : Set ℝ} {f : ℝ → E} :
    MemLp (f ∘ coordinate) 2 (volume.restrict (coordinate ⁻¹' K)) ↔
      MemLp f 2 (volume.restrict K) := by
  rw [← (coordinate_restrict K).map_eq]
  exact coordinate.toHomeomorph.measurableEmbedding.memLp_map_measure_iff.symm

theorem ae_coordinate {K : Set ℝ} {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (coordinate ⁻¹' K), P (coordinate x)) ↔
      ∀ᵐ t ∂volume.restrict K, P t := by
  rw [← (coordinate_restrict K).map_eq]
  exact coordinate.toHomeomorph.measurableEmbedding.ae_map_iff.symm

theorem memLp_point {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} :
    MemLp (point ∘ g) 2 μ ↔ MemLp g 2 μ := by
  constructor
  · intro h
    have hh := coordinate.toContinuousLinearMap.comp_memLp' h
    change MemLp (fun x => coordinate (point (g x))) 2 μ at hh
    simpa only [coordinate_point] using hh
  · intro h
    exact point.toContinuousLinearMap.comp_memLp' h

theorem derivative_coordinate {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (x v : Space 1) :
    fderiv ℝ (φ ∘ coordinate) x v = deriv φ (coordinate x) * coordinate v := by
  rw [fderiv_comp x (hφ (coordinate x)) coordinate.differentiableAt,
    coordinate.fderiv]
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

theorem derivative_point {φ : Space 1 → ℝ} (hφ : Differentiable ℝ φ) (t : ℝ) :
    deriv (φ ∘ point) t = fderiv ℝ φ (point t) (point 1) := by
  exact ((hφ (point t)).hasFDerivAt.comp_hasDerivAt t
    (point.toContinuousLinearMap.hasDerivAt)).deriv

end HotSpots.RealLine
