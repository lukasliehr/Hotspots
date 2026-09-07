import HotSpots.Foundations.WeakGradient

/-!
# The Hilbert graph of the exact weak gradient

The graph is the intersection of the kernels of compact-test continuous
linear functionals on the existing L² Hilbert product. Membership is proved
equivalent to `HasH1Gradient`; no analytic property is assumed in a record.
Blueprint: `lem:weak-test-functionals`, `prop:weak-gradient-hilbert`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots
namespace Sobolev

variable {d : ℕ}

abbrev ScalarL2 (K : Set (Space d)) := Lp ℝ 2 (volume.restrict K)
abbrev VectorL2 (K : Set (Space d)) := Lp (Space d) 2 (volume.restrict K)
abbrev Ambient (K : Set (Space d)) := WithLp 2 (ScalarL2 K × VectorL2 K)

/-- An ambient smooth compact test, with its entire topological support in K. -/
structure Test (K : Set (Space d)) where
  toFun : Space d → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun
  supported : tsupport toFun ⊆ K

instance {K : Set (Space d)} : CoeFun (Test K) (fun _ => Space d → ℝ) := ⟨Test.toFun⟩

variable {K : Set (Space d)}

def Test.scalar (φ : Test K) (v : Space d) : ScalarL2 K :=
  (test_fderiv_memLp φ.smooth φ.compact v).toLp (fun x => (fderiv ℝ φ x) v)

theorem Test.vector_memLp (φ : Test K) (v : Space d) :
    MemLp (fun x => φ x • v) 2 (volume.restrict K) :=
  (φ.smooth.continuous.smul continuous_const).memLp_of_hasCompactSupport
    φ.compact.smul_right

def Test.vector (φ : Test K) (v : Space d) : VectorL2 K :=
  (φ.vector_memLp v).toLp (fun x => φ x • v)

def Test.pair (φ : Test K) (v : Space d) : Ambient K :=
  WithLp.toLp 2 (φ.scalar v, φ.vector v)

/-- The defining distributional identity, expressed as a bounded functional. -/
def Test.functional (φ : Test K) (v : Space d) : Ambient K →L[ℝ] ℝ :=
  innerSL ℝ (φ.pair v)

theorem Test.functional_apply (φ : Test K) (v : Space d) (F : Ambient K) :
    φ.functional v F =
      (∫ x in K, F.fst x * (fderiv ℝ φ x) v) +
      (∫ x in K, inner ℝ (F.snd x) v * φ x) := by
  change inner ℝ (φ.scalar v) F.fst + inner ℝ (φ.vector v) F.snd = _
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [(test_fderiv_memLp (K := K) φ.smooth φ.compact v).coeFn_toLp]
      with x hx
    simp [Test.scalar, hx, RCLike.inner_apply]
  · apply integral_congr_ae
    filter_upwards [(φ.vector_memLp v).coeFn_toLp] with x hx
    change inner ℝ ((φ.vector_memLp v).toLp (fun y => φ y • v) x) (F.snd x) = _
    rw [hx, real_inner_smul_left, real_inner_comm, mul_comm]

theorem Test.functional_bound (φ : Test K) (v : Space d) (F : Ambient K) :
    |φ.functional v F| ≤ ‖φ.pair v‖ * ‖F‖ := by
  exact abs_real_inner_le_norm (φ.pair v) F

/-- The actual weak graph, as an intersection of closed kernels. -/
def graph (K : Set (Space d)) : Submodule ℝ (Ambient K) :=
  ⨅ (φ : Test K) (v : Space d), (φ.functional v).ker

theorem mem_graph_iff (F : Ambient K) :
    F ∈ graph K ↔ HasH1Gradient K F.fst F.snd := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,
    Test.functional_apply, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    refine ⟨Lp.memLp F.fst, Lp.memLp F.snd, ?_⟩
    intro φ hφ hc hs v
    exact h ⟨φ, hφ, hc, hs⟩ v
  · intro h φ v
    exact h.2.2 φ φ.smooth φ.compact φ.supported v

theorem graph_isClosed (K : Set (Space d)) : IsClosed (graph K : Set (Ambient K)) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => isClosed_iInter fun v => (φ.functional v).isClosed_ker

instance graph_completeSpace (K : Set (Space d)) : CompleteSpace (graph K) :=
  (graph_isClosed K).completeSpace_coe

/-- Scalar and gradient coordinates, each continuous in the graph norm. -/
def scalarMap (K : Set (Space d)) : graph K →L[ℝ] ScalarL2 K :=
  (WithLp.fstL 2 ℝ (ScalarL2 K) (VectorL2 K)).comp (graph K).subtypeL

def gradientMap (K : Set (Space d)) : graph K →L[ℝ] VectorL2 K :=
  (WithLp.sndL 2 ℝ (ScalarL2 K) (VectorL2 K)).comp (graph K).subtypeL

theorem norm_scalarMap_le (u : graph K) : ‖scalarMap K u‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le (ScalarL2 K) u.val

theorem norm_gradientMap_le (u : graph K) : ‖gradientMap K u‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le (ScalarL2 K) u.val

/-- The energy form uses the gradient coordinates of actual weak pairs. -/
def energy (u w : graph K) : ℝ := inner ℝ (gradientMap K u) (gradientMap K w)

theorem energy_integral (u w : graph K) :
    energy u w = ∫ x in K, inner ℝ (gradientMap K u x) (gradientMap K w x) :=
  L2.inner_def _ _

theorem graph_inner (u w : graph K) :
    inner ℝ u w = inner ℝ (scalarMap K u) (scalarMap K w) + energy u w := rfl

theorem energy_nonneg (u : graph K) : 0 ≤ energy u u := by
  exact real_inner_self_nonneg

theorem energy_symm (u w : graph K) : energy u w = energy w u := real_inner_comm _ _

theorem energy_bound (u w : graph K) : |energy u w| ≤ ‖u‖ * ‖w‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_gradientMap_le u) (norm_gradientMap_le w)
      (norm_nonneg _) (norm_nonneg _))

theorem hasH1Gradient (u : graph K) :
    HasH1Gradient K (scalarMap K u) (gradientMap K u) :=
  (mem_graph_iff u.val).mp u.property

/-- Every original weak pair gives an element of the constructed graph. -/
def ofHasH1Gradient {f : Space d → ℝ} {G : Space d → Space d}
    (h : HasH1Gradient K f G) : graph K :=
  ⟨WithLp.toLp 2 (h.1.toLp f, h.2.1.toLp G),
    (mem_graph_iff _).mpr (h.congr h.1.coeFn_toLp.symm h.2.1.coeFn_toLp.symm)⟩

theorem scalar_ofHasH1Gradient {f : Space d → ℝ} {G : Space d → Space d}
    (h : HasH1Gradient K f G) :
    scalarMap K (ofHasH1Gradient h) =ᵐ[volume.restrict K] f :=
  h.1.coeFn_toLp

theorem gradient_ofHasH1Gradient {f : Space d → ℝ} {G : Space d → Space d}
    (h : HasH1Gradient K f G) :
    gradientMap K (ofHasH1Gradient h) =ᵐ[volume.restrict K] G :=
  h.2.1.coeFn_toLp

theorem scalarMap_injective (hK : IsOpen K) : Function.Injective (scalarMap K) := by
  intro u w h
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact h
  · apply Lp.ext
    have hw : HasH1Gradient K (scalarMap K u) (gradientMap K w) := by
      rw [h]
      exact hasH1Gradient w
    exact (hasH1Gradient u).unique hw hK

end Sobolev
end HotSpots
