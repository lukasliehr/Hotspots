import HotSpots.Regularity.Elliptic.L2OperatorMultiplier
import HotSpots.Regularity.Elliptic.CoordinateVectorField
import HotSpots.Regularity.Elliptic.RawWeakOrder

/-! The complete linear space of original weak equation/data tuples. The
PDE is imposed by closed kernels against all prescribed H1 tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.EllipticData
variable {d m : ℕ} {D : Set (Space d)}

abbrev Ambient (D : Set (Space d)) (m : ℕ) :=
  Sobolev.graph D × (WeakArray.graph D m × (Fin d → WeakArray.graph D (m + 1)))

def uMap (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.graph D :=
  ContinuousLinearMap.fst ℝ _ _

def fMap (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] WeakArray.graph D m :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def gMap (D : Set (Space d)) (m : ℕ) (i : Fin d) : Ambient D m →L[ℝ] WeakArray.graph D (m + 1) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def scalar (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.ScalarL2 D :=
  (Sobolev.scalarMap D).comp (uMap D m)

def gradient (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.VectorL2 D :=
  (Sobolev.gradientMap D).comp (uMap D m)

def source (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.ScalarL2 D :=
  (WeakArray.scalarMap D m).comp (fMap D m)

def vector (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.VectorL2 D :=
  ∑ i, (L2Coordinates.lift (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ) i).comp
    ((WeakArray.scalarMap D (m + 1)).comp (gMap D m i))

theorem vector_eq (x : Ambient D m) : vector D m x =
    L2Coordinates.reconstruct (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ)
      (fun i => WeakArray.scalarMap D (m + 1) (gMap D m i x)) := by
  simp only [vector, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    L2Coordinates.reconstruct]

theorem vector_coordinate (x : Ambient D m) (i : Fin d) :
    (fun y => inner ℝ (EuclideanSpace.single i 1) (vector D m x y)) =ᵐ[volume.restrict D]
      WeakArray.scalarMap D (m + 1) (gMap D m i x) := by
  rw [vector_eq]
  simpa only [EuclideanSpace.basisFun_apply] using
    L2Coordinates.reconstruct_coordinate_ae (volume.restrict D)
      (EuclideanSpace.basisFun (Fin d) ℝ) (fun i => WeakArray.scalarMap D (m + 1) (gMap D m i x)) i

theorem source_order (x : Ambient D m) : WeakArray.RawOrder D m (source D m x) :=
  ⟨fMap D m x, EventuallyEq.rfl⟩

theorem vector_order (x : Ambient D m) (i : Fin d) :
    WeakArray.RawOrder D (m + 1) (fun y => inner ℝ (EuclideanSpace.single i 1) (vector D m x y)) :=
  ⟨gMap D m i x, (vector_coordinate x i).symm⟩

structure Test (D : Set (Space d)) (P : (Space d → ℝ) → Prop) where
  value : Space d → ℝ
  derivative : Space d → Space d
  weak : HasH1Gradient D value derivative
  admissible : P value

variable (A : Space d → Space d →L[ℝ] Space d) (hA : AEStronglyMeasurable A (volume.restrict D))
  {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ y ∂volume.restrict D, ‖A y‖ ≤ C)
  (P : (Space d → ℝ) → Prop)

def Test.residual (t : Test D P) (m : ℕ) : Ambient D m →L[ℝ] ℝ :=
  (innerSL ℝ (t.weak.2.1.toLp t.derivative)).comp
      ((L2Operator.map A hA hC hb).comp (gradient D m)) -
    (innerSL ℝ (t.weak.1.toLp t.value)).comp (source D m) -
    (innerSL ℝ (t.weak.2.1.toLp t.derivative)).comp (vector D m)

theorem Test.residual_apply (t : Test D P) (x : Ambient D m) :
    t.residual A hA hC hb P m x =
      (∫ y in D, inner ℝ (A y (gradient D m x y)) (t.derivative y)) -
      (∫ y in D, source D m x y * t.value y) -
      ∫ y in D, inner ℝ (vector D m x y) (t.derivative y) := by
  change inner ℝ (t.weak.2.1.toLp t.derivative) (L2Operator.map A hA hC hb (gradient D m x)) -
    inner ℝ (t.weak.1.toLp t.value) (source D m x) -
    inner ℝ (t.weak.2.1.toLp t.derivative) (vector D m x) = _
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  congr 1
  · congr 1
    · apply integral_congr_ae
      filter_upwards [t.weak.2.1.coeFn_toLp, L2Operator.map_ae A hA hC hb (gradient D m x)] with y hy hz
      rw [hy, hz, real_inner_comm]
    · apply integral_congr_ae
      filter_upwards [t.weak.1.coeFn_toLp] with y hy
      simp only [hy, RCLike.inner_apply, conj_trivial]
  · apply integral_congr_ae
    filter_upwards [t.weak.2.1.coeFn_toLp] with y hy
    rw [hy, real_inner_comm]

def space (m : ℕ) : Submodule ℝ (Ambient D m) :=
  ⨅ t : Test D P, (t.residual A hA hC hb P m).ker

theorem space_isClosed (m : ℕ) : IsClosed (space A hA hC hb P m : Set (Ambient D m)) := by
  simp only [space, Submodule.coe_iInf]
  exact isClosed_iInter fun t => (t.residual A hA hC hb P m).isClosed_ker

instance space_completeSpace (m : ℕ) : CompleteSpace (space A hA hC hb P m) :=
  (space_isClosed A hA hC hb P m).completeSpace_coe

theorem mem_space_iff (x : Ambient D m) : x ∈ space A hA hC hb P m ↔
    ∀ (φ : Space d → ℝ) (Dφ : Space d → Space d), HasH1Gradient D φ Dφ → P φ →
      (∫ y in D, inner ℝ (A y (gradient D m x y)) (Dφ y)) =
        (∫ y in D, source D m x y * φ y) + ∫ y in D, inner ℝ (vector D m x y) (Dφ y) := by
  simp only [space, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Test.residual_apply]
  constructor
  · intro h φ Dφ hw hp
    have ht := h ⟨φ, Dφ, hw, hp⟩
    dsimp only at ht
    linarith
  · intro h t
    have ht := h t.value t.derivative t.weak t.admissible
    linarith

end HotSpots.EllipticData
