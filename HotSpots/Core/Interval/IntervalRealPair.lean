import HotSpots.Core.Interval.IntervalAbsoluteValue

/-! Construct actual weighted graph elements from real weak pairs and identify
their scalar norm and energy using the exact weighted integral formula. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Interval

open RealLine WeightedSobolev

def ofRealPair {A : ℝ} (W : Weight (domain A)) {f g : ℝ → ℝ}
    (h : HasWeakDerivative (Ioo 0 A) f g) : graph W :=
  ofHasH1Gradient W (weakDerivative_iff_gradient.mp h)

theorem ofRealPair_scalar {A : ℝ} (W : Weight (domain A)) {f g : ℝ → ℝ}
    (h : HasWeakDerivative (Ioo 0 A) f g) :
    (scalarMap W (ofRealPair W h) ∘ point) =ᵐ[volume.restrict (Ioo 0 A)] f := by
  have he := scalar_ofHasH1Gradient W (weakDerivative_iff_gradient.mp h)
  have hi := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq (W.ae_iff.mp he)
  change (fun t => scalarMap W (ofRealPair W h) (point t)) =ᵐ[volume.restrict (Ioo 0 A)]
    (fun t => f (coordinate (point t))) at hi
  filter_upwards [hi] with t ht
  simp only [Function.comp_apply]
  simpa only [coordinate_point] using ht

theorem ofRealPair_gradient {A : ℝ} (W : Weight (domain A)) {f g : ℝ → ℝ}
    (h : HasWeakDerivative (Ioo 0 A) f g) :
    (coordinate ∘ gradientMap W (ofRealPair W h) ∘ point) =ᵐ[volume.restrict (Ioo 0 A)] g := by
  have he := gradient_ofHasH1Gradient W (weakDerivative_iff_gradient.mp h)
  have hi := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq (W.ae_iff.mp he)
  change (fun t => gradientMap W (ofRealPair W h) (point t)) =ᵐ[volume.restrict (Ioo 0 A)]
    (fun t => point (g (coordinate (point t)))) at hi
  filter_upwards [hi] with t ht
  simp only [Function.comp_apply]
  simpa only [coordinate_point] using congrArg coordinate ht

theorem graph_energy_real {A : ℝ} (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (u : graph W) :
    energy W u u = ∫ t in Ioo 0 A, w t * (coordinate (gradientMap W u (point t))) ^ 2 := by
  rw [energy_integral W u u,
    hIntegral (fun x => inner ℝ (gradientMap W u x) (gradientMap W u x))]
  simp only [inner_eq, sq]

theorem graph_scalar_norm_real {A : ℝ} (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (u : graph W) :
    ‖scalarMap W u‖ ^ 2 = ∫ t in Ioo 0 A, w t * (scalarMap W u (point t)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, scalar_inner_integral W (scalarMap W u) (scalarMap W u),
    hIntegral (fun x => scalarMap W u x * scalarMap W u x)]
  simp only [sq]

theorem ofRealPair_energy {A : ℝ} (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    {f g : ℝ → ℝ} (h : HasWeakDerivative (Ioo 0 A) f g) :
    energy W (ofRealPair W h) (ofRealPair W h) = ∫ t in Ioo 0 A, w t * (g t) ^ 2 := by
  rw [graph_energy_real W w hIntegral]
  apply integral_congr_ae
  filter_upwards [ofRealPair_gradient W h] with t ht
  change coordinate (gradientMap W (ofRealPair W h) (point t)) = g t at ht
  rw [ht]

theorem ofRealPair_scalar_norm {A : ℝ} (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    {f g : ℝ → ℝ} (h : HasWeakDerivative (Ioo 0 A) f g) :
    ‖scalarMap W (ofRealPair W h)‖ ^ 2 = ∫ t in Ioo 0 A, w t * (f t) ^ 2 := by
  rw [graph_scalar_norm_real W w hIntegral]
  apply integral_congr_ae
  filter_upwards [ofRealPair_scalar W h] with t ht
  change scalarMap W (ofRealPair W h) (point t) = f t at ht
  rw [ht]

end HotSpots.Interval
