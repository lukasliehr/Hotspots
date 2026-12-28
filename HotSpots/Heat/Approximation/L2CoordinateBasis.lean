import HotSpots.Barrel.Angular.L2InnerMultiplier
import HotSpots.Heat.Approximation.HilbertProductBasis

/-! Multiplying a scalar Hilbert basis by the finite Euclidean coordinate
basis constructs the vector-valued L2 Hilbert basis. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Coordinates

variable {α E I J : Type*} [MeasurableSpace α] (μ : Measure α)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
  (e : OrthonormalBasis I ℝ E)

def lift (i : I) : Lp ℝ 2 μ →L[ℝ] Lp E 2 μ :=
  L2VectorMultiplier.map (fun _ => e i) aestronglyMeasurable_const zero_le_one
    (Eventually.of_forall fun _ => (e.orthonormal.norm_eq_one i).le)

def coordinate (i : I) : Lp E 2 μ →L[ℝ] Lp ℝ 2 μ :=
  L2InnerMultiplier.map (fun _ => e i) aestronglyMeasurable_const zero_le_one
    (Eventually.of_forall fun _ => (e.orthonormal.norm_eq_one i).le)

theorem lift_ae (i : I) (f : Lp ℝ 2 μ) :
    lift μ e i f =ᵐ[μ] (fun x => f x • e i) := L2VectorMultiplier.map_ae _ _ _ _ f

theorem coordinate_ae (i : I) (G : Lp E 2 μ) :
    coordinate μ e i G =ᵐ[μ] (fun x => inner ℝ (e i) (G x)) :=
  L2InnerMultiplier.map_ae _ _ _ _ G

theorem lift_inner (i : I) (f : Lp ℝ 2 μ) (G : Lp E 2 μ) :
    inner ℝ (lift μ e i f) G = inner ℝ f (coordinate μ e i G) :=
  L2InnerMultiplier.multiplication_inner _ _ _ _ f G

theorem coordinate_lift (i k : I) (f : Lp ℝ 2 μ) :
    coordinate μ e i (lift μ e k f) = (inner ℝ (e i) (e k)) • f := by
  apply Lp.ext
  filter_upwards [coordinate_ae μ e i (lift μ e k f), lift_ae μ e k f,
    Lp.coeFn_smul (inner ℝ (e i) (e k)) f] with x hc hl hs
  rw [hc, hl, hs, real_inner_smul_right]
  exact mul_comm _ _

theorem coordinate_separates (G : Lp E 2 μ) (h : ∀ i, coordinate μ e i G = 0) : G = 0 := by
  apply Lp.ext
  have ha (i : I) : ∀ᵐ x ∂μ, inner ℝ (e i) (G x) = 0 := by
    have hi := coordinate_ae μ e i G
    rw [h i] at hi
    filter_upwards [hi, Lp.coeFn_zero ℝ 2 μ] with x hx hz
    exact hx.symm.trans hz
  filter_upwards [ae_all_iff.mpr ha, Lp.coeFn_zero E 2 μ] with x hx hz
  rw [hz]
  change G x = 0
  have he := e.sum_repr' (G x)
  simpa only [hx, zero_smul, Finset.sum_const_zero] using he.symm

def family (b : HilbertBasis J ℝ (Lp ℝ 2 μ)) : I × J → Lp E 2 μ :=
  fun ij => lift μ e ij.1 (b ij.2)

theorem family_inner (b : HilbertBasis J ℝ (Lp ℝ 2 μ)) (i k : I × J) :
    inner ℝ (family μ e b i) (family μ e b k) =
      inner ℝ (e i.1) (e k.1) * inner ℝ (b i.2) (b k.2) := by
  rw [family, family, lift_inner, coordinate_lift, real_inner_smul_right]

theorem family_orthonormal (b : HilbertBasis J ℝ (Lp ℝ 2 μ)) :
    Orthonormal ℝ (family μ e b) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i k
  rw [family_inner, orthonormal_iff_ite.mp e.orthonormal,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases h1 : i.1 = k.1 <;> by_cases h2 : i.2 = k.2 <;> simp [h1, h2, Prod.ext_iff]

theorem family_complete (b : HilbertBasis J ℝ (Lp ℝ 2 μ)) :
    (Submodule.span ℝ (range (family μ e b)))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro G hG
  change G = 0
  apply coordinate_separates μ e
  intro i
  apply HilbertWeak.eq_zero_of_basis_inner b
  intro j
  rw [← lift_inner]
  exact (Submodule.mem_orthogonal _ _).mp hG _
    (Submodule.subset_span (mem_range_self (i, j)))

def basis (b : HilbertBasis J ℝ (Lp ℝ 2 μ)) : HilbertBasis (I × J) ℝ (Lp E 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (family_orthonormal μ e b) (family_complete μ e b)

end HotSpots.L2Coordinates
