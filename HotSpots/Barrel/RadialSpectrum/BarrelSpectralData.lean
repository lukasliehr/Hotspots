import HotSpots.Barrel.RadialSpectrum.BarrelSpectrum

/-! Compact packaging of the proved spectral conclusions, with abstract
weights to keep later construction parameters out of typeclass elaboration. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Barrel
open WeightedSobolev

structure SpectralLimitData {k : ℕ} {D : Set (Space k)} {V : Weight D} {ho : IsOpen D} {T : ℝ}
    (F : RadialSpectralFamily V ho T) (lam : ℝ) (u : graph V) where
  value_tendsto : Tendsto F.value atTop (𝓝 lam)
  eventually_simple : ∀ᶠ j in atTop, Module.finrank ℝ
    (Variational.formEigenspace (scalarMap (F.weight j)) (F.value j)) = 1
  eigenfunction : ∀ j, graph (F.weight j)
  eigen : ∀ j, IsFormEigenfunction (F.weight j) (F.value j) (eigenfunction j)
  unit : ∀ j, ‖scalarMap (F.weight j) (eigenfunction j)‖ = 1
  orientation : ∀ᶠ j in atTop, 0 < inner ℝ
    (scalarMap V (F.average j (eigenfunction j))) (scalarMap V u)
  weighted_limit : Tendsto (fun j => scalarMap V (F.average j (eigenfunction j))) atTop (𝓝 (scalarMap V u))
  ordinary_limit : Tendsto (fun j => V.toBase ℝ (scalarMap V (F.average j (eigenfunction j))))
    atTop (𝓝 (V.toBase ℝ (scalarMap V u)))

end HotSpots.Barrel
