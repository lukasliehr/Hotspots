import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialTail
import HotSpots.Barrel.RadialSpectrum.BarrelUnweightedSpectrum
import HotSpots.Barrel.RadialSpectrum.BarrelSpectralData

/-! The spectral limit of the barrels: the actual unweighted
barrels, including the proved lifted Rayleigh test, supply all prerequisites. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)

theorem first_energy (u : graph B.weight) (hm : ∫ x, scalarMap B.weight u x ∂B.weight.measure = 0) :
    B.value * ‖scalarMap B.weight u‖ ^ 2 ≤ energy B.weight u u := by
  let := bounded_domain_finite B.domain.2.2.1
  exact first_energy_of_integral_zero B.weight B.domain.2.1 B.domain.2.2.2.isPreconnected
    B.spectrum (convexSpectrum_zero _ _ _ _ _ _) u hm

namespace SpectralTail
variable {B : PolynomialBase D} {T : ℝ} {hT : 0 < T} (S : SpectralTail B hT)

theorem every_first_radial (j : ℕ) {ν : ℝ} {f : Space (k + (S.start + j)) → ℝ}
    (hf : IsFirstNeumannEigenfunction (Barrel.domain (S.start + j) D
      (radius (S.start + j) T B.potential)) ν f) :
    ∃ g : Lp ℝ 2 (weightedPhysicalMeasure (S.start + j) D
      (radius (S.start + j) T B.potential) (B.barrelDensity hT _ (S.positive j) (S.large j)).ennDensity),
      (fun q => f (angularAssembly k (S.start + j) q)) =ᵐ[
        (weightedPhysicalMeasure (S.start + j) D (radius (S.start + j) T B.potential)
          (B.barrelDensity hT _ (S.positive j) (S.large j)).ennDensity).prod
            (Polar.sphereProbability (S.start + j))] (fun q => g q.1) := by
  letI : NeZero (S.start + j) := ⟨(S.positive j).ne'⟩
  obtain ⟨u, hu, _⟩ := B.barrel_unit_exists hT _ (S.positive j) (S.large j)
  have hfirst := B.barrel_form_first hT _ (S.positive j) (S.large j) u hu
  have he : ν = B.barrelValue hT _ (S.positive j) (S.large j) :=
    le_antisymm (hf.2.2 _ _ hfirst.1 hfirst.2.1) (hfirst.2.2 _ _ hf.1 hf.2.1)
  rw [he] at hf
  apply angular_exclusion_weak (S.positive j) (B.barrelDensity hT _ (S.positive j) (S.large j))
    B.domain.2.1 (radius_continuousOn _ _ B.continuous) B.domain.2.2.1
    (B.barrel_smooth hT _ (S.positive j) (S.large j))
    (show 0 < Real.sqrt (2 * T * (S.start + j : ℕ)) by
      have h := S.positive j
      positivity)
    (fun x hx => radius_le_scale _ _ (B.bounds x (subset_closure hx)).1)
    ((B.barrel_eigen_iff hT _ (S.positive j) (S.large j)).mpr hf.2.1)
  rw [angularThreshold_sqrt hT (S.positive j)]
  exact S.gap j

end SpectralTail

structure ActualSpectralLimit {T : ℝ} (hT : 0 < T) (u : graph B.weight) where
  tail : SpectralTail B hT
  data : SpectralLimitData tail.family B.value u

theorem actual_barrel_spectral {T : ℝ} (hT : 0 < T) (hsep : 2 * T * B.value < 1)
    (u : graph B.weight) (hu : IsFormEigenfunction B.weight B.value u) (hn : ‖scalarMap B.weight u‖ = 1)
    (hsimple : Module.finrank ℝ (Variational.formEigenspace (scalarMap B.weight) B.value) = 1) :
    Nonempty (ActualSpectralLimit B hT u) := by
  obtain ⟨S⟩ := B.exists_spectralTail hT hsep
  obtain ⟨hval, hsim, G, hG, hcor, hw, hl⟩ := S.family.spectral_limit B.weight_compact B.spectrum
    B.first_energy S.upper u hu hn hsimple
  exact ⟨⟨S, ⟨hval, hsim, G, (fun j => (hG j).1), (fun j => (hG j).2), hcor, hw, hl⟩⟩⟩

theorem actual_first {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) (j : ℕ) :
    IsFirstNeumannEigenfunction (Barrel.domain (A.tail.start + j) D
      (radius (A.tail.start + j) T B.potential)) (A.tail.family.value j)
        (scalarMap (A.tail.family.weight j) (A.data.eigenfunction j)) :=
  B.barrel_form_first hT _ (A.tail.positive j) (A.tail.large j) _ (A.data.eigen j)

theorem actual_simple {T : ℝ} {hT : 0 < T} {u : graph B.weight}
    (A : ActualSpectralLimit B hT u) :
    ∀ᶠ j in atTop, IsSimpleFirstNeumannEigenfunction (Barrel.domain (A.tail.start + j) D
      (radius (A.tail.start + j) T B.potential)) (A.tail.family.value j)
        (scalarMap (A.tail.family.weight j) (A.data.eigenfunction j)) := by
  filter_upwards [A.data.eventually_simple] with j hj
  exact simple_of_form (A.tail.family.weight j) (A.tail.family.value j) (A.data.eigenfunction j)
    (A.data.eigen j) hj
    (fun ν f => B.barrel_eigen_iff hT _ (A.tail.positive j) (A.tail.large j))
    (B.actual_first A j)


theorem actual_oriented_limit {T : ℝ} {hT : 0 < T} (S : SpectralTail B hT)
    (u : graph B.weight) (hu : IsFormEigenfunction B.weight B.value u) (hn : ‖scalarMap B.weight u‖ = 1)
    (hsimple : Module.finrank ℝ (Variational.formEigenspace (scalarMap B.weight) B.value) = 1)
    (G : ∀ j, graph (S.family.weight j))
    (hG : ∀ j, IsFormEigenfunction (S.family.weight j) (S.family.value j) (G j))
    (hunit : ∀ j, ‖scalarMap (S.family.weight j) (G j)‖ = 1)
    (hcor : ∀ᶠ j in atTop, 0 < inner ℝ (scalarMap B.weight (S.family.average j (G j)))
      (scalarMap B.weight u)) :
    Tendsto (fun j => B.weight.toBase ℝ (scalarMap B.weight (S.family.average j (G j))))
      atTop (𝓝 (B.weight.toBase ℝ (scalarMap B.weight u))) :=
  ((B.weight.toBase ℝ).continuous.tendsto _).comp
    (S.family.oriented_average_tendsto B.weight_compact B.spectrum B.first_energy S.upper u hu hn hsimple
      G hG hunit hcor)

end HotSpots.Barrel.PolynomialBase
