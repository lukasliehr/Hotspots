import HotSpots.Regularity.SmoothHeat.SpectralFiniteArrays
import HotSpots.Regularity.SmoothHeat.SpectralPolynomialDecay
import HotSpots.Regularity.SmoothHeat.HilbertCoefficientTail

/-! Finite heat sums and all their time derivatives in actual finite weak
arrays. Quantitative bounds retain the true L2 coefficient tails. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev
open Spectral
variable {d r : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}

def SpectralArrayData.heatJet (E : SpectralArrayData W s r) (S : Finset ℕ)
    (k : ℕ) (t : ℝ) (f : ScalarL2 W) : WeakArray.graph D (2 * r) :=
  E.finite S (fun i => heatJetFactor k (Variational.formValue (scalarMap W) s i) t * inner ℝ f (s.basis i))

def SpectralArrayData.heatBound (E : SpectralArrayData W s r) (k : ℕ) (a : ℝ) : ℝ :=
  E.bound * ∑ j ∈ Finset.range (r + 1), polynomialBound (k + j) a

theorem SpectralArrayData.heatBound_nonneg (E : SpectralArrayData W s r) (k : ℕ)
    {a : ℝ} (ha : 0 < a) : 0 ≤ E.heatBound k a :=
  mul_nonneg E.bound_nonneg (Finset.sum_nonneg fun j _ => polynomialBound_nonneg (k + j) ha)

theorem SpectralArrayData.heatJet_deriv (E : SpectralArrayData W s r) (S : Finset ℕ)
    (k : ℕ) (t : ℝ) (f : ScalarL2 W) :
    HasDerivAt (fun t => E.heatJet S k t f) (E.heatJet S (k + 1) t f) t := by
  unfold heatJet SpectralArrayData.finite
  have h := HasDerivAt.fun_sum (u := S) (fun i _ => ((heatJetFactor_deriv k
    (Variational.formValue (scalarMap W) s i) t).mul_const (inner ℝ f (s.basis i))).smul_const (E.eigen i))
  simpa only [Finset.sum_apply] using! h

theorem SpectralArrayData.heatJet_smooth (E : SpectralArrayData W s r) (S : Finset ℕ)
    (k : ℕ) (f : ScalarL2 W) : ContDiff ℝ ∞ (fun t => E.heatJet S k t f) := by
  unfold heatJet SpectralArrayData.finite
  exact ContDiff.sum fun i _ => ((heatJetFactor_smooth k _).mul contDiff_const).smul contDiff_const

theorem SpectralArrayData.heatJet_norm_le (E : SpectralArrayData W s r) (S : Finset ℕ)
    (k : ℕ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (f : ScalarL2 W) :
    ‖E.heatJet S k t f‖ ≤ E.heatBound k a * ‖f‖ := by
  let μ := Variational.formValue (scalarMap W) s
  have hp (i : ℕ) : 0 ≤ μ i := Variational.formValue_nonneg _ s (scalarMap_norm_le_one W) i
  apply (E.finite_bound S (fun i => heatJetFactor k (μ i) t * inner ℝ f (s.basis i))).trans
  rw [heatBound, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ E.bound_nonneg
  apply Finset.sum_le_sum
  intro j hj
  rw [finitePower_scalar]
  have h := finite_multiplier_norm_le_input s.basis S f (fun i => heatJetFactor k (μ i) t * μ i ^ j)
    (polynomialBound_nonneg (k + j) ha) (fun i _ => heatJetFactor_power_bound k j ha hat (hp i))
  have he : (∑ i ∈ S,
      ((heatJetFactor k (μ i) t * inner ℝ f (s.basis i)) * μ i ^ j) • s.basis i) =
      ∑ i ∈ S, ((heatJetFactor k (μ i) t * μ i ^ j) * inner ℝ f (s.basis i)) • s.basis i := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  change ‖∑ i ∈ S, ((heatJetFactor k (μ i) t * inner ℝ f (s.basis i)) * μ i ^ j) • s.basis i‖ ≤ _
  rw [he]
  exact h

theorem SpectralArrayData.heatJet_tail_le (E : SpectralArrayData W s r) (N M k : ℕ)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (f : ScalarL2 W) :
    ‖E.heatJet (Finset.Ico N M) k t f‖ ≤ E.heatBound k a * ‖coefficientTail s.basis N f‖ := by
  have he : E.heatJet (Finset.Ico N M) k t f =
      E.heatJet (Finset.Ico N M) k t (coefficientTail s.basis N f) := by
    unfold heatJet SpectralArrayData.finite
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [coefficientTail_inner s.basis N i (Finset.mem_Ico.mp hi).1]
  rw [he]
  exact E.heatJet_norm_le _ k ha hat _

theorem SpectralArrayData.heatJet_sub (E : SpectralArrayData W s r) (N M k : ℕ)
    (hNM : N ≤ M) (t : ℝ) (f : ScalarL2 W) :
    E.heatJet (Finset.range M) k t f - E.heatJet (Finset.range N) k t f =
      E.heatJet (Finset.Ico N M) k t f := by
  unfold heatJet SpectralArrayData.finite
  exact (Finset.sum_Ico_eq_sub _ hNM).symm

end HotSpots.WeightedSobolev
