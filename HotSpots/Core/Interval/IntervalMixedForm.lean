import HotSpots.Core.Interval.IntervalMixedEquation

/-! Exact correspondence between real mixed tests and the actual closed form
subspace. This discharges the variational premise of mixed regularity.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem form_weak_test {A μ : ℝ} (w : Weight (domain A)) (u : graph w)
    {v : Space 1 → ℝ} {Dv : Space 1 → Space 1} (hv : HasH1Gradient (domain A) v Dv)
    (hi : energy w u (ofHasH1Gradient w hv) =
      μ * inner ℝ (scalarMap w u) (scalarMap w (ofHasH1Gradient w hv))) :
    (∫ x, inner ℝ (gradientMap w u x) (Dv x) ∂w.measure) =
      μ * ∫ x, scalarMap w u x * v x ∂w.measure := by
  rw [energy_integral, scalar_inner_integral] at hi
  have hG := gradient_ofHasH1Gradient w hv
  have hF := scalar_ofHasH1Gradient w hv
  calc
    _ = ∫ x, inner ℝ (gradientMap w u x) (gradientMap w (ofHasH1Gradient w hv) x) ∂w.measure := by
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      rw [hx]
    _ = μ * ∫ x, scalarMap w u x * scalarMap w (ofHasH1Gradient w hv) x ∂w.measure := hi
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      rw [hx]

theorem real_test_mem_mixed {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    {v h : ℝ → ℝ} (hv : HasWeakDerivative (Ioo 0 A) v h) (hz : ZeroLeft A v) :
    ofHasH1Gradient w (weakDerivative_iff_gradient.mp hv) ∈ mixedSpace hA w := by
  rw [mem_mixedSpace, ← zeroLeft_iff_weightedTrace]
  apply hz.congr
  have heq := scalar_ofHasH1Gradient w (weakDerivative_iff_gradient.mp hv)
  have hi := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq (w.ae_iff.mp heq)
  change (fun t => scalarMap w (ofHasH1Gradient w (weakDerivative_iff_gradient.mp hv)) (point t))
    =ᵐ[volume.restrict (Ioo 0 A)] (fun t => v (coordinate (point t))) at hi
  filter_upwards [hi] with t ht
  simp only [coordinate_point] at ht
  simp only [Function.comp_apply]
  exact ht.symm

theorem mixedEquation_iff_form {A μ : ℝ} (hA : 0 < A) (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (u : graph W) :
    MixedEquation A μ w (scalarMap W u ∘ point)
      (coordinate ∘ gradientMap W u ∘ point) ↔
    ∀ v : graph W, v ∈ mixedSpace hA W → energy W u v =
      μ * inner ℝ (scalarMap W u) (scalarMap W v) := by
  constructor
  · intro heq v hmem
    rw [energy_integral W u v,
      scalar_inner_integral W (scalarMap W u) (scalarMap W v)]
    rw [hIntegral (fun x => inner ℝ (gradientMap W u x) (gradientMap W v x)),
      hIntegral (fun x => scalarMap W u x * scalarMap W v x)]
    have hz := (zeroLeft_iff_weightedTrace hA W v).mpr hmem
    have hv := weak_pair_of_original (hasH1Gradient W v)
    have hi := heq (scalarMap W v ∘ point) (coordinate ∘ gradientMap W v ∘ point) hv hz
    simpa only [Function.comp_apply, inner_eq, mul_assoc] using hi
  · intro heq v h hv hz
    have hi := form_weak_test W u (weakDerivative_iff_gradient.mp hv)
      (heq _ (real_test_mem_mixed hA W hv hz))
    change (∫ x, inner ℝ (gradientMap W u x) (point (h (coordinate x))) ∂W.measure) =
      μ * ∫ x, scalarMap W u x * v (coordinate x) ∂W.measure at hi
    rw [hIntegral (fun x => inner ℝ (gradientMap W u x) (point (h (coordinate x)))),
      hIntegral (fun x => scalarMap W u x * v (coordinate x))] at hi
    simpa only [Function.comp_apply, coordinate_point, inner_eq, mul_assoc] using hi

theorem mixed_form_classical_regularity {A μ : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (u : mixedSpace hA (continuousWeight hA w hw.continuousOn hp))
    (hu : Variational.IsEigenfunction (subspaceScalarMap (continuousWeight hA w hw.continuousOn hp)
      (mixedSpace hA (continuousWeight hA w hw.continuousOn hp))) μ u) :
    ∃ c : ClassicalFlux A μ w
      (scalarMap (continuousWeight hA w hw.continuousOn hp) u.val ∘ point)
      (coordinate ∘ gradientMap (continuousWeight hA w hw.continuousOn hp) u.val ∘ point),
        c.value 0 = 0 ∧ c.flux A = 0 := by
  apply mixed_classical_regularity hA hw hp
    (weak_pair_of_original (hasH1Gradient _ u.val))
    ((zeroLeft_iff_weightedTrace hA _ u.val).mpr u.property)
  apply (mixedEquation_iff_form hA _ w
    (continuousWeight_integral_ambient hA w hw.continuousOn hp) u.val).mpr
  intro v hv
  exact (subspace_variational_energy _ _ u ⟨v, hv⟩).symm.trans (hu.2 ⟨v, hv⟩)

end HotSpots.Interval
