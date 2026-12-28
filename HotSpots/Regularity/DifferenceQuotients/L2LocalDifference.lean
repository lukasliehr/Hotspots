import HotSpots.Regularity.DifferenceQuotients.L2DifferenceOperators
import HotSpots.Regularity.DifferenceQuotients.L2LineAverageRepresentative
import HotSpots.Heat.Approximation.L2RestrictionOperators

/-! Restrict the actual ambient difference quotient. The AC line identity gives
its exact contraction bound and strong derivative limit on the smaller set. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Translation
variable {d : ℕ}

theorem line_integral_congr {f g : Space d → ℝ} (he : f =ᵐ[volume] g) (v : Space d) (h : ℝ) :
    (fun x => ∫ θ in (0 : ℝ)..1, f (x + (θ * h) • v)) =ᵐ[volume]
      (fun x => ∫ θ in (0 : ℝ)..1, g (x + (θ * h) • v)) := by
  have hs := (line_sample_preserving v h).quasiMeasurePreserving.ae_eq he
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae hx

def localDifference (S : Set (Space d)) (f : Scalar d) (v : Space d) (h : ℝ) :
    Lp ℝ 2 (volume.restrict S) := L2Restriction.restrict rfl (difference f v h)

theorem localDifference_ae (S : Set (Space d)) (f : Scalar d) (v : Space d) (h : ℝ) :
    localDifference S f v h =ᵐ[volume.restrict S]
      (fun x => (f (x + h • v) - f x) / h) :=
  (L2Restriction.restrict_ae rfl (difference f v h)).trans
    ((difference_ae f v h).filter_mono (ae_mono Measure.restrict_le_self))

theorem localDifference_eq_average (S : Set (Space d)) (f g : Scalar d) (v : Space d) (h : ℝ)
    (he : (fun x => (f (x + h • v) - f x) / h) =ᵐ[volume.restrict S]
      (fun x => ∫ θ in (0 : ℝ)..1, g (x + (θ * h) • v))) :
    localDifference S f v h = L2Restriction.restrict rfl (lineAverage g v h) := by
  apply Lp.ext
  exact (localDifference_ae S f v h).trans (he.trans
    (((L2Restriction.restrict_ae rfl (lineAverage g v h)).trans
      ((lineAverage_ae g v h).filter_mono (ae_mono Measure.restrict_le_self))).symm))

theorem localDifference_norm_le (S : Set (Space d)) (f g : Scalar d) (v : Space d) (h : ℝ)
    (he : (fun x => (f (x + h • v) - f x) / h) =ᵐ[volume.restrict S]
      (fun x => ∫ θ in (0 : ℝ)..1, g (x + (θ * h) • v))) :
    ‖localDifference S f v h‖ ≤ ‖g‖ := by
  rw [localDifference_eq_average S f g v h he]
  exact (L2Restriction.restrict_norm_le rfl _).trans (lineAverage_norm_le g v h)

theorem localDifference_tendsto (S : Set (Space d)) (hS : MeasurableSet S)
    (f g : Scalar d) (v : Space d)
    (he : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      (fun x => (f (x + h • v) - f x) / h) =ᵐ[volume.restrict S]
        (fun x => ∫ θ in (0 : ℝ)..1, g (x + (θ * h) • v))) :
    Tendsto (localDifference S f v) (𝓝[≠] 0) (𝓝 (L2Restriction.restrict rfl g)) := by
  have ht := ((L2Restriction.restrictL hS (show volume.restrict S = volume.restrict S from rfl)).continuous.tendsto g).comp
    (lineAverage_tendsto_zero g v)
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he] with h hh
  exact (localDifference_eq_average S f g v h hh).symm

end HotSpots.L2Translation
