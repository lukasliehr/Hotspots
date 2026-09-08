import HotSpots.Foundations.LocalWeightEllipticRegularity

/-! Actual compatible finite weak arrays of Neumann eigenvectors and their
finite linear combinations, constructed from the audited elliptic estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeightedSobolev
variable {d r : ℕ} {D : Set (Space d)} (W : Weight D)
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))

structure SpectralArrayData (r : ℕ) where
  eigen : ℕ → WeakArray.graph D (2 * r)
  eigen_scalar : ∀ i, WeakArray.scalarMap D (2 * r) (eigen i) = W.toBase ℝ (s.basis i)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  finite_bound : ∀ (S : Finset ℕ) (a : ℕ → ℝ),
    ‖∑ i ∈ S, a i • eigen i‖ ≤ bound *
      ∑ j ∈ Finset.range (r + 1), ‖scalarMap W (finitePower W s S a j)‖

variable {W s}

def SpectralArrayData.finite (E : SpectralArrayData W s r) (S : Finset ℕ) (a : ℕ → ℝ) :
    WeakArray.graph D (2 * r) := ∑ i ∈ S, a i • E.eigen i

theorem SpectralArrayData.finite_scalar (E : SpectralArrayData W s r) (S : Finset ℕ) (a : ℕ → ℝ) :
    WeakArray.scalarMap D (2 * r) (E.finite S a) =
      W.toBase ℝ (scalarMap W (finitePower W s S a 0)) := by
  simp only [SpectralArrayData.finite, map_sum, map_smul, E.eigen_scalar,
    finitePower_scalar, pow_zero, mul_one]

theorem spectral_array_data_of_estimate (hD : IsOpen D)
    (hreg : ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset ℕ) (a : ℕ → ℝ),
      ∃ U : WeakArray.graph D (2 * r),
        WeakArray.scalarMap D (2 * r) U = W.toBase ℝ (scalarMap W (finitePower W s S a 0)) ∧
        ‖U‖ ≤ M * ∑ j ∈ Finset.range (r + 1), ‖scalarMap W (finitePower W s S a j)‖) :
    Nonempty (SpectralArrayData W s r) := by
  classical
  obtain ⟨M, hM, h⟩ := hreg
  have hi (i : ℕ) : ∃ U : WeakArray.graph D (2 * r),
      WeakArray.scalarMap D (2 * r) U = W.toBase ℝ (s.basis i) := by
    obtain ⟨U, hU, _⟩ := h {i} (fun _ => 1)
    exact ⟨U, by simpa only [finitePower_scalar, pow_zero, mul_one,
      Finset.sum_singleton, one_smul] using hU⟩
  choose e he using hi
  refine ⟨⟨e, he, M, hM, ?_⟩⟩
  intro S a
  obtain ⟨U, hU, hn⟩ := h S a
  have hu : (∑ i ∈ S, a i • e i) = U := by
    apply WeakArray.scalarMap_injective hD
    simp only [map_sum, map_smul, he, hU, finitePower_scalar, pow_zero, mul_one]
  rwa [hu]

end HotSpots.WeightedSobolev

namespace HotSpots
open WeightedSobolev
variable {n : ℕ} {q w : Space (n + 1) → ℝ} {c : ℝ} {O : Set (Space (n + 1))}

theorem local_weight_spectral_arrays
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O)
    (hw : ContDiffOn ℝ ∞ w O) (hp : ∀ x ∈ O, 0 < w x)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}] w)
    (s : CompactSpectrum.OrderedData (Variational.resolvent (WeightedSobolev.scalarMap W))) (r : ℕ) :
    Nonempty (SpectralArrayData W s r) :=
  spectral_array_data_of_estimate (isOpen_lt hq.continuous continuous_const)
    (local_weight_finite_spectral_estimate hq hb hr hO hDO hw hp W hdensity s r)

end HotSpots
