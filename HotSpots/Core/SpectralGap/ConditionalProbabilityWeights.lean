import HotSpots.Core.SpectralGap.ConditionalFubini
import HotSpots.Core.SpectralGap.NormalizedIntegrals

/-! The joint and marginal probability weights retain the exact
conditional-integral identity because their actual masses agree. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open WeightedSobolev

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]

def jointProbability : Weight (Cylinder.domain A B) :=
  (jointWeight hA hε ho a hc ha hR).normalize
    (open_domain_measure_ne_zero (Cylinder.domain_open ho) (Cylinder.domain_nonempty hA hn))

def marginalProbability : Weight B :=
  (marginalWeight hA hε ho a hc ha hR).normalize (open_domain_measure_ne_zero ho hn)

instance jointProbability_isProbability :
    IsProbabilityMeasure (jointProbability hA hε ho a hc ha hR hn).measure :=
  BoundedWeight.probabilityMeasure_normalize _ _

instance marginalProbability_isProbability :
    IsProbabilityMeasure (marginalProbability hA hε ho a hc ha hR hn).measure :=
  BoundedWeight.probabilityMeasure_normalize _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem probability_fiberAverage_integrable {F : Space (n + 1) → E}
    (hF : Integrable F (jointProbability hA hε ho a hc ha hR hn).measure) :
    Integrable (fiberAverage A ε a F) (marginalProbability hA hε ho a hc ha hR hn).measure := by
  apply ((marginalWeight hA hε ho a hc ha hR).integrable_normalize_iff _ _).mpr
  apply fiberAverage_integrable hA hε ho a hc ha hR
  exact ((jointWeight hA hε ho a hc ha hR).integrable_normalize_iff _ _).mp hF

theorem probability_integral_eq_marginal_average {F : Space (n + 1) → E}
    (hF : Integrable F (jointProbability hA hε ho a hc ha hR hn).measure) :
    (∫ z, F z ∂(jointProbability hA hε ho a hc ha hR hn).measure) =
      ∫ y, fiberAverage A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure := by
  have hi : Integrable F (jointWeight hA hε ho a hc ha hR).measure :=
    ((jointWeight hA hε ho a hc ha hR).integrable_normalize_iff _ _).mp hF
  unfold jointProbability marginalProbability
  rw [BoundedWeight.integral_normalize, BoundedWeight.integral_normalize,
    joint_marginal_mass_real hA hε ho a hc ha hR,
    joint_integral_eq_marginal_average hA hε ho a hc ha hR hi]

end HotSpots.ConditionalKernel
