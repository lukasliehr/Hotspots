import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum
import HotSpots.Regularity.Elliptic.WeightedNeumannEquation

/-! Finite sums of the actual form eigenvectors and their spectral powers.
Their full weak identity and H1 energy estimate are derived by finite sums. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))

def finitePower (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) : graph W :=
  ∑ i ∈ S, (c i * Variational.formValue (scalarMap W) s i ^ r) • Variational.formVector (scalarMap W) s i

theorem finitePower_scalar (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) :
    scalarMap W (finitePower W s S c r) = ∑ i ∈ S, (c i * Variational.formValue (scalarMap W) s i ^ r) • s.basis i := by
  simp only [finitePower, map_sum, map_smul, Variational.formVector_scalar]

theorem finitePower_shift (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) :
    finitePower W s S (fun i => c i * Variational.formValue (scalarMap W) s i) r =
      finitePower W s S c (r + 1) := by
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [pow_succ]
  ring

theorem finitePower_equation (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) (v : graph W) :
    energy W (finitePower W s S c r) v = inner ℝ (scalarMap W (finitePower W s S c (r + 1))) (scalarMap W v) := by
  have hlin : energy W (finitePower W s S c r) v =
      ∑ i ∈ S, (c i * Variational.formValue (scalarMap W) s i ^ r) *
        energy W (Variational.formVector (scalarMap W) s i) v := by
    simp only [energy, finitePower, map_sum, map_smul, sum_inner, real_inner_smul_left]
  rw [hlin, finitePower_scalar, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← variational_energy, (Variational.formVector_eigen (scalarMap W) s i).2 v,
    Variational.formVector_scalar, real_inner_smul_left, pow_succ]
  ring

theorem finitePower_norm_le (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) :
    ‖finitePower W s S c r‖ ≤ ‖scalarMap W (finitePower W s S c r)‖ +
      ‖scalarMap W (finitePower W s S c (r + 1))‖ := by
  let u := finitePower W s S c r
  let f := scalarMap W (finitePower W s S c (r + 1))
  have he : ‖u‖ ^ 2 = ‖scalarMap W u‖ ^ 2 + inner ℝ f (scalarMap W u) := by
    rw [← real_inner_self_eq_norm_sq, graph_inner, finitePower_equation, real_inner_self_eq_norm_sq]
  have hinner := real_inner_le_norm f (scalarMap W u)
  apply (sq_le_sq₀ (norm_nonneg u) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have hf := norm_nonneg f
  have hu := norm_nonneg (scalarMap W u)
  nlinarith only [he, hinner, hf, hu, sq_nonneg ‖f‖]

theorem finitePower_neumann {w : Space d → ℝ}
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ) :
    NeumannEquation D w (Sobolev.gradientMap D (toBaseGraph W (finitePower W s S c r)))
      (W.toBase ℝ (scalarMap W (finitePower W s S c (r + 1)))) :=
  form_equation_neumann W hdensity _ _ (finitePower_equation W s S c r)

end HotSpots.WeightedSobolev
