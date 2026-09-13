import HotSpots.Foundations.DirichletSubcritical
import HotSpots.Foundations.DirichletHeatSpectrum
import HotSpots.Foundations.SpectralHeatIntegral
import HotSpots.Foundations.ExponentialApproximation

/-! Finite heat integrals recover the actual subcritical Dirichlet solution. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem value_nonnegative (j : ℕ) : 0 ≤ value W hd ho hb hc hn j := by
  apply (vector_eigen W hd ho hb hc hn j).eigenvalue_nonneg
  rw [inclusion_energy]
  exact energy_nonneg W _

def heatIntegral (μ : ℝ) (f : ScalarL2 W) (L : ℝ) : ScalarL2 W :=
  ∫ t in (0 : ℝ)..L, Real.exp (μ * t) • heat W hd ho hb hc hn t.toNNReal f

theorem heatIntegral_inner (μ : ℝ) (f h : ScalarL2 W) (L : ℝ) :
    inner ℝ (heatIntegral W hd ho hb hc hn μ f L) h =
      ∫ t in (0 : ℝ)..L, inner ℝ (Real.exp (μ * t) • heat W hd ho hb hc hn t.toNNReal f) h :=
  Spectral.finiteHeatIntegral_inner (spectrum W hd ho hb hc hn).basis
    (value W hd ho hb hc hn) (value_nonnegative W hd ho hb hc hn) μ f h L

theorem heatIntegral_smul (μ c : ℝ) (f : ScalarL2 W) (L : ℝ) :
    heatIntegral W hd ho hb hc hn μ (c • f) L = c • heatIntegral W hd ho hb hc hn μ f L := by
  unfold heatIntegral
  simp_rw [map_smul, smul_comm (Real.exp (μ * _)) c]
  exact intervalIntegral.integral_smul c _

theorem inverse_coefficient (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)
    (f : ScalarL2 W) (j : ℕ) :
    (value W hd ho hb hc hn j - μ) *
      inner ℝ (inverse W hd ho hb hc hn μ hμ hgap f) ((spectrum W hd ho hb hc hn).basis j) =
        inner ℝ f ((spectrum W hd ho hb hc hn).basis j) := by
  let u := inverseLift W hd ho hb hc hn μ hμ hgap f
  let v := vector W hd ho hb hc hn j
  have hv : energy W v.val u.val = value W hd ho hb hc hn j *
      inner ℝ (scalarMap W v.val) (scalarMap W u.val) :=
    (inclusion_energy W v u).symm.trans ((vector_eigen W hd ho hb hc hn j).2 u)
  have hs : scalarMap W v.val = (spectrum W hd ho hb hc hn).basis j := vector_scalar W hd ho hb hc hn j
  have he := inverseLift_variational W hd ho hb hc hn μ hμ hgap f v
  change energy W u.val v.val - μ * inner ℝ (scalarMap W u.val) (scalarMap W v.val) =
    inner ℝ f (scalarMap W v.val) at he
  rw [energy_symm W v.val u.val, hs, real_inner_comm (scalarMap W u.val) ((spectrum W hd ho hb hc hn).basis j)] at hv
  rw [hs] at he
  change (value W hd ho hb hc hn j - μ) * inner ℝ (scalarMap W u.val)
    ((spectrum W hd ho hb hc hn).basis j) = _
  nlinarith

theorem inverse_heatIntegral_remainder (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : μ < value W hd ho hb hc hn 0) (f : ScalarL2 W) {L : ℝ} (hL : 0 ≤ L) :
    inverse W hd ho hb hc hn μ hμ hgap f - heatIntegral W hd ho hb hc hn μ f L =
      Real.exp (μ * L) • heat W hd ho hb hc hn L.toNNReal (inverse W hd ho hb hc hn μ hμ hgap f) :=
  Spectral.finiteHeatIntegral_remainder (spectrum W hd ho hb hc hn).basis
    (value W hd ho hb hc hn) (value_nonnegative W hd ho hb hc hn) μ f
    (inverse W hd ho hb hc hn μ hμ hgap f) hL
    (fun j => hgap.trans_le (value_ge_ground W hd ho hb hc hn j))
    (inverse_coefficient W hd ho hb hc hn μ hμ hgap f)

theorem inverse_heatIntegral_error (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : μ < value W hd ho hb hc hn 0) (f : ScalarL2 W) {L : ℝ} (hL : 0 ≤ L) :
    ‖inverse W hd ho hb hc hn μ hμ hgap f - heatIntegral W hd ho hb hc hn μ f L‖ ≤
      Real.exp (-(value W hd ho hb hc hn 0 - μ) * L) * (‖f‖ / (value W hd ho hb hc hn 0 - μ)) := by
  have he := Spectral.finiteHeatIntegral_remainder_norm (spectrum W hd ho hb hc hn).basis
    (value W hd ho hb hc hn) (value_nonnegative W hd ho hb hc hn) μ
    (value W hd ho hb hc hn 0) f (inverse W hd ho hb hc hn μ hμ hgap f) hL hgap
    (value_ge_ground W hd ho hb hc hn) (inverse_coefficient W hd ho hb hc hn μ hμ hgap f)
  exact he.trans (mul_le_mul_of_nonneg_left (inverse_norm_le W hd ho hb hc hn μ hμ hgap f)
    (Real.exp_pos _).le)

variable [IsFiniteMeasure (volume.restrict D)]

theorem solution_heatIntegral_error (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : μ < value W hd ho hb hc hn 0) {L : ℝ} (hL : 0 ≤ L) :
    ‖scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val -
      μ • heatIntegral W hd ho hb hc hn μ (FiniteMean.oneL2 W.measure) L‖ ≤
      (μ / (value W hd ho hb hc hn 0 - μ)) *
        Real.exp (-(value W hd ho hb hc hn 0 - μ) * L) * ‖FiniteMean.oneL2 W.measure‖ := by
  have he := inverse_heatIntegral_error W hd ho hb hc hn μ hμ hgap (μ • FiniteMean.oneL2 W.measure) hL
  rw [heatIntegral_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ] at he
  convert he using 1 <;> first | rfl | ring

theorem solution_heatIntegral_error_measure (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : μ < value W hd ho hb hc hn 0) {L : ℝ} (hL : 0 ≤ L) :
    ‖scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val -
      μ • heatIntegral W hd ho hb hc hn μ (FiniteMean.oneL2 W.measure) L‖ ≤
      (μ / (value W hd ho hb hc hn 0 - μ)) *
        Real.exp (-(value W hd ho hb hc hn 0 - μ) * L) * Real.sqrt (W.measure.real univ) := by
  have hnorm : ‖FiniteMean.oneL2 W.measure‖ = Real.sqrt (W.measure.real univ) := by
    rw [← FiniteMean.oneL2_norm_sq W.measure, Real.sqrt_sq (norm_nonneg _)]
  exact (solution_heatIntegral_error W hd ho hb hc hn μ hμ hgap hL).trans_eq (by rw [hnorm])

theorem solution_heatIntegral_tendsto (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : μ < value W hd ho hb hc hn 0) :
    Tendsto (fun L : ℝ => μ • heatIntegral W hd ho hb hc hn μ (FiniteMean.oneL2 W.measure) L)
      atTop (𝓝 (scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val)) := by
  apply exponential_approximation_tendsto (H := ScalarL2 W)
    (κ := value W hd ho hb hc hn 0 - μ)
    (A := (μ / (value W hd ho hb hc hn 0 - μ)) * ‖FiniteMean.oneL2 W.measure‖)
    _ _ (sub_pos.mpr hgap)
  intro L hL
  have he := solution_heatIntegral_error W hd ho hb hc hn μ hμ hgap hL
  convert he using 1 <;> first | rfl | ring

end HotSpots.Dirichlet
