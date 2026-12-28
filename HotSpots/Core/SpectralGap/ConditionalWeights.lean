import HotSpots.Core.SpectralGap.ConditionalDensities
import HotSpots.Core.SpectralGap.WeightRealIntegral

/-! The actual bounded joint and marginal weights of the conditional
cylinder, constructed from the proved density bounds. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open WeightedSobolev

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)

def jointWeight : Weight (Cylinder.domain A B) :=
  continuousDensityWeight (Cylinder.domain_open ho).measurableSet (jointDensity ε a)
    (jointDensity_continuousOn ε hc) (densityLower_pos A ε b R)
    (fun _ hz => (jointDensity_bounds hA hε ha hR hz).1)
    (fun _ hz => (jointDensity_bounds hA hε ha hR hz).2)

def marginalWeight : Weight B :=
  continuousDensityWeight ho.measurableSet (marginalDensity A ε a)
    (marginalDensity_continuousOn A ε hc) (mul_pos hA (densityLower_pos A ε b R))
    (fun _ hy => (marginalDensity_bounds hA hε ha hR hy).1)
    (fun _ hy => (marginalDensity_bounds hA hε ha hR hy).2)

theorem jointWeight_density :
    (fun z => ((jointWeight hA hε ho a hc ha hR).density z : ℝ)) =ᵐ[volume.restrict (Cylinder.domain A B)]
      jointDensity ε a := continuousDensityWeight_density _ _ _ _ _ _

theorem marginalWeight_density :
    (fun y => ((marginalWeight hA hε ho a hc ha hR).density y : ℝ)) =ᵐ[volume.restrict B]
      marginalDensity A ε a := continuousDensityWeight_density _ _ _ _ _ _

theorem jointWeight_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space (n + 1) → E) :
    (∫ z, F z ∂(jointWeight hA hε ho a hc ha hR).measure) =
      ∫ z in Cylinder.domain A B, jointDensity ε a z • F z :=
  (jointWeight hA hε ho a hc ha hR).integral_real_density (jointWeight_density hA hε ho a hc ha hR) F

theorem marginalWeight_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space n → E) :
    (∫ y, F y ∂(marginalWeight hA hε ho a hc ha hR).measure) =
      ∫ y in B, marginalDensity A ε a y • F y :=
  (marginalWeight hA hε ho a hc ha hR).integral_real_density (marginalWeight_density hA hε ho a hc ha hR) F

end HotSpots.ConditionalKernel
