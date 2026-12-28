import HotSpots.Regularity.Elliptic.EllipticEquationSpace
import HotSpots.Regularity.Elliptic.ChartNeumannTransport

/-! The original scalar Neumann equation defines a complete closed linear
space of (u in H1, F in Hm), with their original Sobolev norms. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.NeumannData
variable {d m : ℕ} {D : Set (Space d)}
  (w : Space d → ℝ) (hw : AEStronglyMeasurable w (volume.restrict D))
  {B : ℝ} (hb : ∀ᵐ x ∂volume.restrict D, ‖w x‖ ≤ B)

include hw hb in
theorem weighted_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Space d → E} (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (fun x => w x • f x) 2 (volume.restrict D) := by
  apply hf.of_le_mul (c := B) (hw.smul hf.1)
  filter_upwards [hb] with x hx
  change ‖w x • f x‖ ≤ B * ‖f x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

abbrev Ambient (D : Set (Space d)) (m : ℕ) := Sobolev.graph D × WeakArray.graph D m

def scalar (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.ScalarL2 D :=
  (Sobolev.scalarMap D).comp (ContinuousLinearMap.fst ℝ _ _)

def gradient (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.VectorL2 D :=
  (Sobolev.gradientMap D).comp (ContinuousLinearMap.fst ℝ _ _)

def source (D : Set (Space d)) (m : ℕ) : Ambient D m →L[ℝ] Sobolev.ScalarL2 D :=
  (WeakArray.scalarMap D m).comp (ContinuousLinearMap.snd ℝ _ _)

def residual (t : EllipticData.Test D (fun _ => True)) (m : ℕ) : Ambient D m →L[ℝ] ℝ :=
  (innerSL ℝ ((weighted_memLp w hw hb t.weak.2.1).toLp (fun x => w x • t.derivative x))).comp
    (gradient D m) -
  (innerSL ℝ ((weighted_memLp w hw hb t.weak.1).toLp (fun x => w x • t.value x))).comp
    (source D m)

theorem residual_apply (t : EllipticData.Test D (fun _ => True)) (x : Ambient D m) :
    residual w hw hb t m x =
      (∫ y in D, inner ℝ (w y • gradient D m x y) (t.derivative y)) -
      ∫ y in D, (w y * source D m x y) * t.value y := by
  change inner ℝ ((weighted_memLp w hw hb t.weak.2.1).toLp _) (gradient D m x) -
    inner ℝ ((weighted_memLp w hw hb t.weak.1).toLp _) (source D m x) = _
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [(weighted_memLp w hw hb t.weak.2.1).coeFn_toLp] with y hy
    rw [hy, real_inner_smul_left, real_inner_smul_left, real_inner_comm]
  · apply integral_congr_ae
    filter_upwards [(weighted_memLp w hw hb t.weak.1).coeFn_toLp] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring

def space (m : ℕ) : Submodule ℝ (Ambient D m) :=
  ⨅ t : EllipticData.Test D (fun _ => True), (residual w hw hb t m).ker

theorem space_isClosed (m : ℕ) : IsClosed (space w hw hb m : Set (Ambient D m)) := by
  simp only [space, Submodule.coe_iInf]
  exact isClosed_iInter fun t => (residual w hw hb t m).isClosed_ker

instance space_complete (m : ℕ) : CompleteSpace (space w hw hb m) :=
  (space_isClosed w hw hb m).completeSpace_coe

theorem mem_space_iff (x : Ambient D m) : x ∈ space w hw hb m ↔
    NeumannEquation D w (gradient D m x) (source D m x) := by
  simp only [space, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    residual_apply, sub_eq_zero]
  constructor
  · intro h φ Dφ hφ
    exact h ⟨φ, Dφ, hφ, trivial⟩
  · intro h t
    exact h t.value t.derivative t.weak

end HotSpots.NeumannData
