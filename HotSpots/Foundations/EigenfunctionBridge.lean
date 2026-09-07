import HotSpots.Foundations.DomainSobolev

/-!
# The exact weak eigenfunction / form correspondence

Both directions quantify over every original `HasH1Gradient` test pair.
This module connects the constructed Hilbert graph to the final predicates.
Blueprint: the eigenfunction part of `prop:weak-eigen-bridge`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}

theorem scalar_inner_integral (f g : ScalarL2 K) :
    inner ℝ f g = ∫ x in K, f x * g x := by
  simp [L2.inner_def, RCLike.inner_apply, mul_comm]

theorem scalar_square_integral (f : ScalarL2 K) :
    (∫ x in K, (f x) ^ 2) = ‖f‖ ^ 2 := by
  simp only [pow_two, ← scalar_inner_integral]
  exact real_inner_self_eq_norm_mul_norm f

theorem scalar_square_pos_iff (f : ScalarL2 K) :
    (0 < ∫ x in K, (f x) ^ 2) ↔ f ≠ 0 := by
  rw [scalar_square_integral]
  constructor
  · intro h hz
    simp [hz] at h
  · intro h
    exact sq_pos_of_pos (norm_pos_iff.mpr h)

/-- Eigenfunctions of the constructed form, with the nonzero scalar L² condition. -/
def IsFormEigenfunction (μ : ℝ) (u : graph K) : Prop :=
  scalarMap K u ≠ 0 ∧
  ∀ w : graph K, energy u w = μ * inner ℝ (scalarMap K u) (scalarMap K w)

theorem isNeumannEigenfunction_iff {μ : ℝ} {f : Space d → ℝ} :
    IsNeumannEigenfunction K μ f ↔
      ∃ u : graph K, IsFormEigenfunction μ u ∧
        scalarMap K u =ᵐ[volume.restrict K] f := by
  constructor
  · rintro ⟨hpos, G, hG, heq⟩
    let u : graph K := ofHasH1Gradient hG
    have hu : scalarMap K u =ᵐ[volume.restrict K] f := scalar_ofHasH1Gradient hG
    have hDu : gradientMap K u =ᵐ[volume.restrict K] G := gradient_ofHasH1Gradient hG
    refine ⟨u, ⟨?_, ?_⟩, hu⟩
    · apply (scalar_square_pos_iff _).mp
      have hi : (∫ x in K, (scalarMap K u x) ^ 2) = ∫ x in K, (f x) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
      rwa [hi]
    · intro w
      rw [energy_integral, scalar_inner_integral]
      have hleft : (∫ x in K, inner ℝ (gradientMap K u x) (gradientMap K w x)) =
          ∫ x in K, inner ℝ (G x) (gradientMap K w x) := by
        apply integral_congr_ae
        filter_upwards [hDu] with x hx
        rw [hx]
      have hright : (∫ x in K, scalarMap K u x * scalarMap K w x) =
          ∫ x in K, f x * scalarMap K w x := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
      rw [hleft, hright]
      exact heq (scalarMap K w) (gradientMap K w) (hasH1Gradient w)
  · rintro ⟨u, ⟨hne, heq⟩, hu⟩
    refine ⟨?_, gradientMap K u, (hasH1Gradient u).congr hu .rfl, ?_⟩
    · have hi : (∫ x in K, (f x) ^ 2) = ∫ x in K, (scalarMap K u x) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
      rw [hi]
      exact (scalar_square_pos_iff _).mpr hne
    · intro v Dv hv
      let w : graph K := ofHasH1Gradient hv
      have hw : scalarMap K w =ᵐ[volume.restrict K] v := scalar_ofHasH1Gradient hv
      have hDw : gradientMap K w =ᵐ[volume.restrict K] Dv := gradient_ofHasH1Gradient hv
      calc
        (∫ x in K, inner ℝ (gradientMap K u x) (Dv x)) = energy u w := by
          rw [energy_integral]
          apply integral_congr_ae
          filter_upwards [hDw] with x hx
          rw [hx]
        _ = μ * inner ℝ (scalarMap K u) (scalarMap K w) := heq w
        _ = μ * (∫ x in K, f x * v x) := by
          rw [scalar_inner_integral]
          congr 1
          apply integral_congr_ae
          filter_upwards [hu, hw] with x hx hy
          rw [hx, hy]

/-- Firstness compares against every positive eigenvalue of the actual form. -/
def IsFirstFormEigenfunction (μ : ℝ) (u : graph K) : Prop :=
  0 < μ ∧ IsFormEigenfunction μ u ∧
  ∀ (ν : ℝ) (w : graph K), 0 < ν → IsFormEigenfunction ν w → μ ≤ ν

theorem isFirstNeumannEigenfunction_iff {μ : ℝ} {f : Space d → ℝ} :
    IsFirstNeumannEigenfunction K μ f ↔
      ∃ u : graph K, IsFirstFormEigenfunction μ u ∧
        scalarMap K u =ᵐ[volume.restrict K] f := by
  constructor
  · rintro ⟨hpos, hf, hfirst⟩
    obtain ⟨u, hu, huf⟩ := isNeumannEigenfunction_iff.mp hf
    refine ⟨u, ⟨hpos, hu, ?_⟩, huf⟩
    intro ν w hν hw
    exact hfirst ν (scalarMap K w) hν
      (isNeumannEigenfunction_iff.mpr ⟨w, hw, .rfl⟩)
  · rintro ⟨u, ⟨hpos, hu, hfirst⟩, huf⟩
    refine ⟨hpos, isNeumannEigenfunction_iff.mpr ⟨u, hu, huf⟩, ?_⟩
    intro ν g hν hg
    obtain ⟨w, hw, _⟩ := isNeumannEigenfunction_iff.mp hg
    exact hfirst ν w hν hw

/-- Simplicity in the graph is genuine scalar proportionality of its elements. -/
def IsSimpleFirstFormEigenfunction (μ : ℝ) (u : graph K) : Prop :=
  IsFirstFormEigenfunction μ u ∧
  ∀ w : graph K, IsFormEigenfunction μ w → ∃ c : ℝ, w = c • u

theorem isSimpleFirstNeumannEigenfunction_iff (hK : IsOpen K)
    {μ : ℝ} {f : Space d → ℝ} :
    IsSimpleFirstNeumannEigenfunction K μ f ↔
      ∃ u : graph K, IsSimpleFirstFormEigenfunction μ u ∧
        scalarMap K u =ᵐ[volume.restrict K] f := by
  constructor
  · rintro ⟨hfirst, hsimple⟩
    obtain ⟨u, hu, huf⟩ := isFirstNeumannEigenfunction_iff.mp hfirst
    refine ⟨u, ⟨hu, ?_⟩, huf⟩
    intro w hw
    obtain ⟨c, hc⟩ := hsimple (scalarMap K w)
      (isNeumannEigenfunction_iff.mpr ⟨w, hw, .rfl⟩)
    refine ⟨c, scalarMap_injective hK ?_⟩
    rw [map_smul]
    apply Lp.ext
    filter_upwards [hc, huf, Lp.coeFn_smul c (scalarMap K u)] with x hx hy hz
    simpa only [hz, Pi.smul_apply, smul_eq_mul, hy] using hx
  · rintro ⟨u, ⟨hfirst, hsimple⟩, huf⟩
    refine ⟨isFirstNeumannEigenfunction_iff.mpr ⟨u, hfirst, huf⟩, ?_⟩
    intro g hg
    obtain ⟨w, hw, hwg⟩ := isNeumannEigenfunction_iff.mp hg
    obtain ⟨c, hc⟩ := hsimple w hw
    refine ⟨c, ?_⟩
    have hmap : scalarMap K w = c • scalarMap K u := by rw [hc, map_smul]
    rw [hmap] at hwg
    filter_upwards [hwg, huf, Lp.coeFn_smul c (scalarMap K u)] with x hx hy hz
    simpa only [hz, Pi.smul_apply, smul_eq_mul, hy] using hx.symm

end HotSpots.Sobolev
