import HotSpots.Sobolev.WeakGradient.DomainSobolev
import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Sharp component bounds and the finite-direction reduction for compact tests. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}

def Test.value (φ : Test K) : ScalarL2 K :=
  (test_memLp φ.smooth φ.compact).toLp φ

theorem Test.value_ae (φ : Test K) : φ.value =ᵐ[volume.restrict K] φ :=
  (test_memLp φ.smooth φ.compact).coeFn_toLp

theorem Test.scalar_ae (φ : Test K) (v : Space d) :
    φ.scalar v =ᵐ[volume.restrict K] (fun x => (fderiv ℝ φ x) v) :=
  (test_fderiv_memLp φ.smooth φ.compact v).coeFn_toLp

theorem Test.vector_ae (φ : Test K) (v : Space d) :
    φ.vector v =ᵐ[volume.restrict K] (fun x => φ x • v) :=
  (φ.vector_memLp v).coeFn_toLp

theorem Test.norm_vector (φ : Test K) (v : Space d) :
    ‖φ.vector v‖ = ‖v‖ * ‖φ.value‖ := by
  have hsq : ‖φ.vector v‖ ^ 2 = (‖v‖ * ‖φ.value‖) ^ 2 := by
    rw [mul_pow, BoundedWeight.l2_norm_sq_integral,
      BoundedWeight.l2_norm_sq_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [φ.vector_ae v, φ.value_ae] with x hx hy
    rw [hx, hy, norm_smul, mul_pow, mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

theorem Test.functional_component_bound (φ : Test K) (v : Space d) (F : Ambient K) :
    |φ.functional v F| ≤ ‖φ.scalar v‖ * ‖F.fst‖ + ‖v‖ * ‖φ.value‖ * ‖F.snd‖ := by
  change |inner ℝ (φ.scalar v) F.fst + inner ℝ (φ.vector v) F.snd| ≤ _
  calc
    _ ≤ |inner ℝ (φ.scalar v) F.fst| + |inner ℝ (φ.vector v) F.snd| := abs_add_le _ _
    _ ≤ ‖φ.scalar v‖ * ‖F.fst‖ + ‖φ.vector v‖ * ‖F.snd‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = _ := by rw [φ.norm_vector]

theorem Test.scalar_add (φ : Test K) (v z : Space d) :
    φ.scalar (v + z) = φ.scalar v + φ.scalar z := by
  apply Lp.ext
  filter_upwards [φ.scalar_ae (v + z), φ.scalar_ae v, φ.scalar_ae z,
    Lp.coeFn_add (φ.scalar v) (φ.scalar z)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change (fderiv ℝ φ x) (v + z) = φ.scalar v x + φ.scalar z x
  rw [h₂, h₃, map_add]

theorem Test.vector_add (φ : Test K) (v z : Space d) :
    φ.vector (v + z) = φ.vector v + φ.vector z := by
  apply Lp.ext
  filter_upwards [φ.vector_ae (v + z), φ.vector_ae v, φ.vector_ae z,
    Lp.coeFn_add (φ.vector v) (φ.vector z)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change φ x • (v + z) = φ.vector v x + φ.vector z x
  rw [h₂, h₃, smul_add]

theorem Test.scalar_smul (φ : Test K) (c : ℝ) (v : Space d) :
    φ.scalar (c • v) = c • φ.scalar v := by
  apply Lp.ext
  filter_upwards [φ.scalar_ae (c • v), φ.scalar_ae v,
    Lp.coeFn_smul c (φ.scalar v)] with x h₁ h₂ h₃
  rw [h₁, h₃]
  change (fderiv ℝ φ x) (c • v) = c • φ.scalar v x
  rw [h₂, map_smul]

theorem Test.vector_smul (φ : Test K) (c : ℝ) (v : Space d) :
    φ.vector (c • v) = c • φ.vector v := by
  apply Lp.ext
  filter_upwards [φ.vector_ae (c • v), φ.vector_ae v,
    Lp.coeFn_smul c (φ.vector v)] with x h₁ h₂ h₃
  rw [h₁, h₃]
  change φ x • (c • v) = c • φ.vector v x
  rw [h₂, smul_comm]

def Test.directionMap (φ : Test K) : Space d →ₗ[ℝ] Ambient K where
  toFun := φ.pair
  map_add' v z := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (φ.scalar_add v z) (φ.vector_add v z)
  map_smul' c v := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (φ.scalar_smul c v) (φ.vector_smul c v)

/-- Any basis suffices, in particular the standard finite orthonormal basis. -/
theorem Test.functional_basis_iff {ι : Type*} (b : Module.Basis ι ℝ (Space d))
    (φ : Test K) (F : Ambient K) :
    (∀ v : Space d, φ.functional v F = 0) ↔ ∀ i, φ.functional (b i) F = 0 := by
  constructor
  · exact fun h i => h (b i)
  · intro h
    let l : Space d →ₗ[ℝ] ℝ := (innerSL ℝ F).toLinearMap.comp φ.directionMap
    have hl (v : Space d) : l v = φ.functional v F := by
      change inner ℝ F (φ.pair v) = inner ℝ (φ.pair v) F
      exact real_inner_comm _ _
    have hz : l = 0 := b.ext (fun i => by simpa only [hl, LinearMap.zero_apply] using h i)
    intro v
    rw [← hl, hz, LinearMap.zero_apply]

theorem mem_graph_iff_basis {ι : Type*} (b : Module.Basis ι ℝ (Space d)) (F : Ambient K) :
    F ∈ graph K ↔ ∀ (φ : Test K) (i : ι), φ.functional (b i) F = 0 := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact forall_congr' fun φ => Test.functional_basis_iff b φ F

end HotSpots.Sobolev
