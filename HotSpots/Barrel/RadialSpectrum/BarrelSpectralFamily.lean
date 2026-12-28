import HotSpots.Barrel.RadialSpectrum.BarrelEigenAverage
import HotSpots.Barrel.RadialSpectrum.BarrelAverageNeg
import HotSpots.Barrel.RadialSpectrum.BarrelSpectralRates
import HotSpots.Barrel.Angular.BarrelAngularExclusion
import HotSpots.Barrel.RadialSpectrum.ChangingSpectralOrientation

/-! The abstract spectral reduction is supplied by the actual radial maps
on a family of probability barrels with the stated geometric hypotheses. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace HotSpots.Barrel
open WeightedSobolev

structure RadialSpectralFamily {k : ℕ} {D : Set (Space k)} (V : Weight D) (ho : IsOpen D) (T : ℝ) where
  p : ℕ → ℕ
  p_pos : ∀ j, 0 < p j
  p_tendsto : Tendsto p atTop atTop
  W : ℕ → BaseWeight D
  R : ℕ → Space k → ℝ
  continuous : ∀ j, ContinuousOn (R j) (closure D)
  positive : ∀ j x, x ∈ D → 0 < R j x
  probability : ∀ j, IsProbabilityMeasure (weightedVolume (p j) D (R j) (W j).ennDensity)
  a : ℕ → ℝ≥0
  a_tendsto : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 0)
  a_small : ∀ j, (a j : ℝ) < 1
  lipschitz : ∀ j, LipschitzOnWith (a j) (R j) D
  C : ℕ → ℝ≥0
  bound : ∀ j x, x ∈ D → R j x ≤ C j
  scale : ∀ j, (C j : ℝ) ^ 2 ≤ 2 * T * (p j : ℕ)
  rmin : ℕ → ℝ
  rmin_pos : ∀ j, 0 < rmin j
  lower : ∀ j x, x ∈ D → rmin j ≤ R j x
  bounded : Bornology.IsBounded D
  nonempty : D.Nonempty
  smoothDensity : ∀ j, SmoothGraphDensity ((W j).onBarrel (p j) ho (continuous j))
  density : ℕ → Space k → ℝ≥0
  measurable : ∀ j, AEMeasurable (density j) V.measure
  density_measure : ∀ j, profileBaseProbability (p j) D (R j) (W j).ennDensity =
    DensityPerturbation.measure (μ := V.measure) (density j)
  delta : ℕ → ℝ
  delta_tendsto : Tendsto delta atTop (𝓝 0)
  density_close : ∀ j, 0 ≤ delta j ∧ delta j ≤ 1 / 2 ∧
    ∀ᵐ x ∂V.measure, |(density j x : ℝ) - 1| ≤ delta j
  value : ℕ → ℝ
  value_ne_zero : ∀ j, value j ≠ 0
  unit_exists : ∀ j, ∃ u : graph ((W j).onBarrel (p j) ho (continuous j)),
    IsFormEigenfunction ((W j).onBarrel (p j) ho (continuous j)) (value j) u ∧
      ‖scalarMap ((W j).onBarrel (p j) ho (continuous j)) u‖ = 1
  gap : ∀ j, value j < (((p j : ℕ) : ℝ) - 1) / (C j : ℝ) ^ 2

namespace RadialSpectralFamily

variable {k : ℕ} {D : Set (Space k)} {V : Weight D} {ho : IsOpen D} {T : ℝ}
  (F : RadialSpectralFamily V ho T)

local instance family_p_neZero (j : ℕ) : NeZero (F.p j : ℕ) := ⟨(F.p_pos j).ne'⟩

abbrev weight (j : ℕ) := (F.W j).onBarrel (F.p j) ho (F.continuous j)

theorem radial (j : ℕ) (u : graph (F.weight j)) (hu : IsFormEigenfunction (F.weight j) (F.value j) u) :
    angularProjection (F.p_pos j) ho (F.continuous j) (F.W j).measurable_ennDensity
      (scalarMap (F.weight j) u) = scalarMap (F.weight j) u := by
  have hC : (0 : ℝ) < F.C j := by
    obtain ⟨x, hx⟩ := F.nonempty
    exact (F.positive j x hx).trans_le (F.bound j x hx)
  have h := congrArg (scalarMap (F.weight j))
    (angular_exclusion_form (F.p_pos j) (F.W j) ho (F.continuous j) F.bounded
      (F.smoothDensity j) hC (F.bound j) hu (F.gap j))
  dsimp only [weight] at h
  rw [angularDenseFormProjection_scalar] at h
  exact h.symm

def average (j : ℕ) : graph (F.weight j) → graph V := by
  letI := F.probability j
  exact graphAverage (F.p_pos j) (F.W j) ho (F.continuous j) (F.positive j)
    (F.lipschitz j) (F.bound j) (F.rmin_pos j) (F.lower j) F.bounded F.nonempty (F.smoothDensity j) V

def reduction : AverageSpectralData V (fun j => k + F.p j)
    (fun j => domain (F.p j) D (F.R j)) F.weight := by
  letI (j : ℕ) := F.probability j
  refine {
    value := F.value
    average := F.average
    density := F.density
    measurable := F.measurable
    delta := F.delta
    delta_tendsto := F.delta_tendsto
    density_close := F.density_close
    error := fun j => 8 * T / ((F.p j : ℕ) * (1 - (F.a j : ℝ)))
    error_tendsto := radial_variance_factor_tendsto T F.p_tendsto F.a_tendsto
    factor := fun j => 1 / (1 - (F.a j : ℝ))
    factor_tendsto := radial_energy_factor_tendsto F.a_tendsto
    unit_exists := F.unit_exists
    estimates := ?_
    pairing := ?_ }
  · intro j u hu hn
    have h := graphAverage_unit_estimates (F.p_pos j) (F.W j) ho (F.continuous j) (F.positive j)
      (F.lipschitz j) (F.bound j) (F.rmin_pos j) (F.lower j) F.bounded F.nonempty (F.smoothDensity j) V
      (F.a_small j) (F.scale j) (F.value_ne_zero j) u hu hn (F.radial j u hu)
    rw [← F.density_measure j]
    exact h
  · intro j u v hu hv hnu hnv
    have h := graphAverage_unit_pairing_error (F.p_pos j) (F.W j) ho (F.continuous j) (F.positive j)
      (F.lipschitz j) (F.bound j) (F.rmin_pos j) (F.lower j) F.bounded F.nonempty (F.smoothDensity j) V
      (F.a_small j) (F.scale j) u v hu hv hnu hnv (F.radial j u hu) (F.radial j v hv)
    rw [← F.density_measure j]
    exact h

theorem average_scalar_neg (j : ℕ) (u : graph (F.weight j)) :
    scalarMap V (F.average j (-u)) = -scalarMap V (F.average j u) := by
  letI := F.probability j
  exact graphAverage_scalar_neg (F.p_pos j) (F.W j) ho (F.continuous j) (F.positive j)
    (F.lipschitz j) (F.bound j) (F.rmin_pos j) (F.lower j) F.bounded F.nonempty (F.smoothDensity j) V u

end RadialSpectralFamily
end HotSpots.Barrel
