import HotSpots.Core.Interval.IntervalMixedHeatScaling
import HotSpots.Core.Interval.IntervalFluxRegularity
import HotSpots.Core.Interval.IntervalProbabilityWeight

/-! Every eigenvector of the probability-normalized mixed interval form has
a genuine closed-interval classical representative.  The proof transports
the form vector through the exact constant normalization and then applies
the established one-dimensional regularity theorem. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.RealLine.ClassicalFlux

def congrBacking {A μ : ℝ} {w f g F G : ℝ → ℝ}
    (c : ClassicalFlux A μ w f g)
    (hf : f =ᵐ[volume.restrict (Ioo 0 A)] F)
    (hg : g =ᵐ[volume.restrict (Ioo 0 A)] G) :
    ClassicalFlux A μ w F G where
  value := c.value
  flux := c.flux
  value_contDiff := c.value_contDiff
  flux_contDiff := c.flux_contDiff
  value_ae := c.value_ae.trans hf
  flux_ae := c.flux_ae.trans (hg.mono fun t ht => congrArg (fun q => w t * q) ht)
  value_derivative := c.value_derivative
  flux_derivative := c.flux_derivative

end HotSpots.RealLine.ClassicalFlux

namespace HotSpots.IntervalPerturbation

open HotSpots.Interval RealLine WeightedSobolev

theorem scaled_mixed_classical_regularity {A μ : ℝ} (hA : 0 < A)
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ 1 w (Icc 0 A))
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) (s : ℝ≥0) (hs : 0 < s)
    (u : mixedSpace hA ((continuousWeight hA w hw.continuousOn hp).scale s hs))
    (hu : Variational.IsEigenfunction
      (mixedInclusion hA ((continuousWeight hA w hw.continuousOn hp).scale s hs)) μ u) :
    ∃ c : ClassicalFlux A μ w
        (scalarMap ((continuousWeight hA w hw.continuousOn hp).scale s hs) u.val ∘ point)
        (coordinate ∘ gradientMap
          ((continuousWeight hA w hw.continuousOn hp).scale s hs) u.val ∘ point),
      c.value 0 = 0 ∧ c.flux A = 0 := by
  let W := continuousWeight hA w hw.continuousOn hp
  let V := W.scale s hs
  let u₀ : mixedSpace hA W := changeMixedWeight hA V W u
  have hback : changeMixedWeight hA W V u₀ = u := by
    apply Subtype.ext
    exact changeWeight_inverse V W u.val
  have huV : Variational.IsEigenfunction (mixedInclusion hA V) μ
      (changeMixedWeight hA W V u₀) := by
    rw [hback]
    exact hu
  have hu₀ : Variational.IsEigenfunction (mixedInclusion hA W) μ u₀ :=
    (changeMixedWeight_scale_eigen_iff hA W s hs u₀).mp huV
  obtain ⟨c, hc0, hcA⟩ := mixed_form_classical_regularity hA w hw hp u₀ hu₀
  have hscalarBase : scalarMap W u₀.val =ᵐ[W.measure]
      scalarMap V u.val := by
    change scalarMap W (changeWeight V W u.val) =ᵐ[W.measure] _
    exact changeWeight_scalar_ae V W u.val
  have hgradBase : gradientMap W u₀.val =ᵐ[W.measure]
      gradientMap V u.val := by
    change gradientMap W (changeWeight V W u.val) =ᵐ[W.measure] _
    exact changeWeight_gradient_ae V W u.val
  have hscalar := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (W.ae_iff.mp hscalarBase)
  have hgrad := ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (W.ae_iff.mp hgradBase)).fun_comp coordinate
  let c' := c.congrBacking hscalar hgrad
  refine ⟨c', ?_, ?_⟩
  · exact hc0
  · exact hcA

theorem normalized_mixed_classical_regularity {A μ : ℝ} (hA : 0 < A)
    (a ε : ℝ)
    (u : mixedSpace hA (probabilityWeight hA a ε))
    (hu : Variational.IsEigenfunction (mixedInclusion hA (probabilityWeight hA a ε)) μ u) :
    ∃ c : ClassicalFlux A μ (density a ε)
        (scalarMap (probabilityWeight hA a ε) u.val ∘ point)
        (coordinate ∘ gradientMap (probabilityWeight hA a ε) u.val ∘ point),
      c.value 0 = 0 ∧ c.flux A = 0 := by
  let W := boundedDensity hA a ε
  let hD : volume.restrict (domain A) ≠ 0 := domain_measure_ne_zero hA
  let s : ℝ≥0 := (W.measure univ).toNNReal⁻¹
  have hs : 0 < s := by
    exact inv_pos.mpr (ENNReal.toNNReal_pos (W.mass_ne_zero hD) W.mass_lt_top.ne)
  exact scaled_mixed_classical_regularity hA (density a ε)
    ((density_smooth a ε).of_le (by simp)).contDiffOn
    (fun x _ => density_pos a ε x) s hs u hu

end HotSpots.IntervalPerturbation
