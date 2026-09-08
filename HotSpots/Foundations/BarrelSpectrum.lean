import HotSpots.Foundations.BarrelSpectralFamily

/-! Blueprint `prop:barrel-spectrum`: eigenvalue convergence, eventual
simplicity and the oriented radial-average limit, including ordinary L2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace HotSpots.Barrel.RadialSpectralFamily
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} {V : Weight D} {ho : IsOpen D} {T : ℝ}
  (F : RadialSpectralFamily V ho T) [IsProbabilityMeasure V.measure]
  (hc : IsCompactOperator (scalarMap V))
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap V)))
  {lam : ℝ}
  (hmin : ∀ f : graph V, (∫ x, scalarMap V f x ∂V.measure) = 0 → lam * ‖scalarMap V f‖ ^ 2 ≤ energy V f f)
  (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, F.value j < lam + ε)
  (u : graph V) (hu : IsFormEigenfunction V lam u) (hnu : ‖scalarMap V u‖ = 1)
  (hsimple : Module.finrank ℝ (Variational.formEigenspace (scalarMap V) lam) = 1)

include hc s hmin hupper hu hnu hsimple

theorem spectral_limit :
    Tendsto F.value atTop (𝓝 lam) ∧
    (∀ᶠ j in atTop, Module.finrank ℝ (Variational.formEigenspace (scalarMap (F.weight j)) (F.value j)) = 1) ∧
    ∃ G : ∀ j, graph (F.weight j),
      (∀ j, IsFormEigenfunction (F.weight j) (F.value j) (G j) ∧ ‖scalarMap (F.weight j) (G j)‖ = 1) ∧
      (∀ᶠ j in atTop, 0 < inner ℝ (scalarMap V (F.average j (G j))) (scalarMap V u)) ∧
      Tendsto (fun j => scalarMap V (F.average j (G j))) atTop (𝓝 (scalarMap V u)) ∧
      Tendsto (fun j => V.toBase ℝ (scalarMap V (F.average j (G j)))) atTop (𝓝 (V.toBase ℝ (scalarMap V u))) := by
  let := bounded_domain_finite F.bounded
  have hval := F.reduction.eigenvalues_tendsto ho hc s hmin hupper
  have hsim := F.reduction.eventually_simple ho hc s hmin hval u hu hnu hsimple
    (fun j => domain_open (F.p j) ho (F.continuous j))
  obtain ⟨G, hG, hcor, hlim⟩ := F.reduction.exists_oriented_limit ho hc s hmin hval u hu hnu hsimple F.average_scalar_neg
  refine ⟨hval, hsim, G, hG, hcor, hlim, ?_⟩
  exact ((V.toBase ℝ).continuous.tendsto (scalarMap V u)).comp hlim

theorem oriented_average_tendsto (G : ∀ j, graph (F.weight j))
    (hG : ∀ j, IsFormEigenfunction (F.weight j) (F.value j) (G j))
    (hunit : ∀ j, ‖scalarMap (F.weight j) (G j)‖ = 1)
    (hcor : ∀ᶠ j in atTop, 0 < inner ℝ (scalarMap V (F.average j (G j))) (scalarMap V u)) :
    Tendsto (fun j => scalarMap V (F.average j (G j))) atTop (𝓝 (scalarMap V u)) := by
  let := bounded_domain_finite F.bounded
  exact F.reduction.oriented_tendsto ho hc s hmin (F.reduction.eigenvalues_tendsto ho hc s hmin hupper)
    u hu hnu hsimple G hG hunit hcor

end HotSpots.Barrel.RadialSpectralFamily
