import HotSpots.Spectrum.Dirichlet.DirichletPoisson
import HotSpots.Spectrum.Forms.ConstantMode

/-! The actual boundary-one solution below the first Dirichlet value. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  [IsFiniteMeasure (volume.restrict D)]
  (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)

def solutionZ : space W := inverseLift W hd ho hb hc hn μ hμ hgap (μ • FiniteMean.oneL2 W.measure)

def solution : graph W := constantOne W + (solutionZ W hd ho hb hc hn μ hμ hgap).val

theorem solution_scalar : scalarMap W (solution W hd ho hb hc hn μ hμ hgap) =
    FiniteMean.oneL2 W.measure + scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val := by
  rw [solution, map_add, constantOne_scalar]

theorem solution_energy (v : graph W) :
    energy W (solution W hd ho hb hc hn μ hμ hgap) v =
      energy W (solutionZ W hd ho hb hc hn μ hμ hgap).val v := by
  simp only [solution, energy, map_add, constantOne_gradient, zero_add]

theorem solution_variational (v : space W) :
    energy W (solution W hd ho hb hc hn μ hμ hgap) v.val =
      μ * inner ℝ (scalarMap W (solution W hd ho hb hc hn μ hμ hgap)) (scalarMap W v.val) := by
  have he := inverseLift_variational W hd ho hb hc hn μ hμ hgap (μ • FiniteMean.oneL2 W.measure) v
  rw [real_inner_smul_left] at he
  rw [solution_energy, solution_scalar, inner_add_left]
  change energy W (solutionZ W hd ho hb hc hn μ hμ hgap).val v.val -
    μ * inner ℝ (scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val) (scalarMap W v.val) = _ at he
  linarith

theorem solutionZ_nonnegative :
    ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val x := by
  apply inverse_nonnegative W hd ho hb hc hn μ hμ hgap
  filter_upwards [FiniteMean.smul_oneL2_ae W.measure μ] with x hx
  rwa [hx]

theorem solution_ge_one : ∀ᵐ x ∂W.measure, 1 ≤ scalarMap W (solution W hd ho hb hc hn μ hμ hgap) x := by
  rw [solution_scalar]
  filter_upwards [solutionZ_nonnegative W hd ho hb hc hn μ hμ hgap,
    Lp.coeFn_add (FiniteMean.oneL2 W.measure) (scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val),
    FiniteMean.oneL2_ae W.measure] with x hx ha h1
  rw [ha, Pi.add_apply, h1]
  linarith

theorem solutionZ_unique (z : space W)
    (hz : ∀ v : space W, energy W (constantOne W + z.val) v.val =
      μ * inner ℝ (scalarMap W (constantOne W + z.val)) (scalarMap W v.val)) :
    z = solutionZ W hd ho hb hc hn μ hμ hgap := by
  apply inverseLift_unique W hd ho hb hc hn μ hμ hgap (μ • FiniteMean.oneL2 W.measure) z
  intro v
  have he := hz v
  have hE : energy W (constantOne W + z.val) v.val = energy W z.val v.val := by
    simp only [energy, map_add, constantOne_gradient, zero_add]
  rw [hE, map_add, constantOne_scalar, inner_add_left] at he
  rw [real_inner_smul_left]
  linarith

theorem solutionZ_poisson_fixed : solutionZ W hd ho hb hc hn μ hμ hgap =
    μ • poissonLift W hd ho hb hc hn (lt_of_le_of_lt hμ hgap)
      (scalarMap W (solution W hd ho hb hc hn μ hμ hgap)) := by
  have he : solutionZ W hd ho hb hc hn μ hμ hgap =
      poissonLift W hd ho hb hc hn (lt_of_le_of_lt hμ hgap)
        (μ • scalarMap W (solution W hd ho hb hc hn μ hμ hgap)) := by
    apply poisson_unique
    intro v
    rw [real_inner_smul_left, ← solution_energy]
    exact solution_variational W hd ho hb hc hn μ hμ hgap v
  rwa [map_smul] at he

theorem solution_poisson_fixed : scalarMap W (solution W hd ho hb hc hn μ hμ hgap) =
    FiniteMean.oneL2 W.measure + μ • poisson W hd ho hb hc hn (lt_of_le_of_lt hμ hgap)
      (scalarMap W (solution W hd ho hb hc hn μ hμ hgap)) := by
  conv_lhs => rw [solution_scalar, solutionZ_poisson_fixed]
  rw [Submodule.coe_smul, map_smul, poisson_scalar]

end HotSpots.Dirichlet
