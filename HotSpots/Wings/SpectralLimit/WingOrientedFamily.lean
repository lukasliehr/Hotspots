import HotSpots.Wings.SpectralLimit.WingOrientedCoreLimit
import HotSpots.Wings.SpectralLimit.ProbabilityEigenUniqueness

/-! Selection and uniqueness of the actual positive-half probability-unit first eigenfamily. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

def HasHalfSigns (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) : Prop :=
  (∀ᵐ z ∂volume.restrict (Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n))),
    0 < scalarMap (weight hc hm hM hn hE ell) F z) ∧
  (∀ᵐ z ∂volume.restrict (slab (-(4 + length m)) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
    scalarMap (weight hc hm hM hn hE ell) F z < 0)

theorem oriented_family_exists (he : ∀ z, E (reflection n z) = E z)
    (ho : ∀ᶠ ell : ℝ in atTop, ∀ F : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F →
      reflectGraph hc hm hM hn hE he ell F = -F) :
    ∃ F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell),
      (∀ ell, IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) (F ell)) ∧
      (∀ ell, (∫ z, scalarMap (weight hc hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc hm hM hn hE ell) = 1) ∧
      ∀ᶠ ell : ℝ in atTop, HasHalfSigns hc hm hM hn hE ell (F ell) := by
  have hex (ell : ℝ) : ∃ F : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F ∧
      (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ^ 2 ∂probability hc hm hM hn hE ell) = 1 ∧
      ((∀ G : graph (weight hc hm hM hn hE ell),
        IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) G →
        reflectGraph hc hm hM hn hE he ell G = -G) → HasHalfSigns hc hm hM hn hE ell F) := by
    by_cases hodd : ∀ G : graph (weight hc hm hM hn hE ell),
        IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) G →
        reflectGraph hc hm hM hn hE he ell G = -G
    · obtain ⟨F, hF, hunit, hp, hm'⟩ := oriented_first_exists hc hm hM hn hE he ell hodd
      exact ⟨F, hF, hunit, fun _ => ⟨hp, hm'⟩⟩
    · obtain ⟨F, hF, hunit⟩ := probability_unit_first_exists hc hm hM hn hE ell
      exact ⟨F, hF, hunit, fun h => (hodd h).elim⟩
  choose F hF hunit hsign using hex
  exact ⟨F, hF, hunit, ho.mono fun ell h => hsign ell h⟩

theorem oriented_first_unique (ell : ℝ)
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap (weight hc hm hM hn hE ell))
      (firstValue hc hm hM hn hE ell)) = 1)
    {F G : graph (weight hc hm hM hn hE ell)}
    (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F)
    (hG : IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) G)
    (hunitF : (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ^ 2 ∂probability hc hm hM hn hE ell) = 1)
    (hunitG : (∫ z, scalarMap (weight hc hm hM hn hE ell) G z ^ 2 ∂probability hc hm hM hn hE ell) = 1)
    (hposF : ∀ᵐ z ∂volume.restrict (Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n))),
      0 < scalarMap (weight hc hm hM hn hE ell) F z)
    (hposG : ∀ᵐ z ∂volume.restrict (Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n))),
      0 < scalarMap (weight hc hm hM hn hE ell) G z) : G = F := by
  have hA : 0 < 4 + length m := by linarith [length_pos hm]
  have hPU : Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)) ⊆ Wing.domain n m :=
    slab_mono (by linarith [length_pos hm]) le_rfl
  exact probability_oriented_eigen_unique (weight hc hm hM hn hE ell)
    (open_domain_measure_ne_zero (Wing.domain_open n m) (Wing.domain_nonempty hn hm)) hdim hF hG hunitF hunitG hPU
    (open_domain_measure_ne_zero (Cylinder.domain_open isOpen_ball)
      (Cylinder.domain_nonempty hA (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))) hposF hposG

end HotSpots.Wing
