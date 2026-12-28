import HotSpots.Core.Interval.IntervalWeakEquation

/-! The mixed weak equation uses the unique representative's left endpoint.
This condition is equivalent to membership in the constructed trace kernel.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine

def ZeroLeft (A : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 A ∧
    F =ᵐ[volume.restrict (Ioo 0 A)] f ∧ F 0 = 0

theorem ZeroLeft.congr {A : ℝ} {f g : ℝ → ℝ} (hf : ZeroLeft A f)
    (heq : f =ᵐ[volume.restrict (Ioo 0 A)] g) : ZeroLeft A g := by
  obtain ⟨F, hF, hFe, h0⟩ := hf
  exact ⟨F, hF, hFe.trans heq, h0⟩

theorem zeroLeft_iff_weightedTrace {A : ℝ} (hA : 0 < A)
    (w : WeightedSobolev.Weight (domain A)) (u : WeightedSobolev.graph w) :
    ZeroLeft A (WeightedSobolev.scalarMap w u ∘ point) ↔ weightedLeftTrace hA w u = 0 := by
  have heq : scalar (WeightedSobolev.toBaseGraph w u) =ᵐ[volume.restrict (Ioo 0 A)]
      (WeightedSobolev.scalarMap w u ∘ point) :=
    (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq (toBaseGraph_scalar_ae w u)
  constructor
  · rintro ⟨F, hF, hFe, h0⟩
    have hc : ContinuousOn F (Icc 0 A) := by simpa only [uIcc_of_le hA.le] using hF.continuousOn
    have hi := representative_eq hA (WeightedSobolev.toBaseGraph w u) hc (hFe.trans heq.symm)
    exact (hi ⟨le_rfl, hA.le⟩).trans h0
  · intro h
    exact ⟨representative hA (WeightedSobolev.toBaseGraph w u),
      representative_ac hA _, (representative_ae hA _).trans heq, h⟩

def MixedEquation (A μ : ℝ) (w f g : ℝ → ℝ) : Prop :=
  ∀ v h : ℝ → ℝ, HasWeakDerivative (Ioo 0 A) v h → ZeroLeft A v →
    (∫ t in Ioo 0 A, w t * g t * h t) = μ * ∫ t in Ioo 0 A, w t * f t * v t

theorem zeroLeft_test {A : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo 0 A) : ZeroLeft A φ := by
  refine ⟨φ, (hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.absolutelyContinuousOnInterval,
    EventuallyEq.rfl, ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun hx => (hs hx).1.false)

theorem mixedEquation_compact_tests {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (heq : MixedEquation A μ w f g) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 A →
      (∫ t in Ioo 0 A, w t * g t * deriv φ t) = μ * ∫ t in Ioo 0 A, w t * f t * φ t := by
  intro φ hφ hc hs
  exact heq φ (deriv φ) (weakDerivative_test hA.le hφ hc) (zeroLeft_test hφ hs)

theorem mixedEquation_linear_test {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (heq : MixedEquation A μ w f g) :
    (∫ t in Ioo 0 A, w t * g t) = μ * ∫ t in Ioo 0 A, w t * f t * t := by
  have hv : HasWeakDerivative (Ioo 0 A) (fun t => t) (fun _ => 1) := by
    simpa only [zero_add, one_mul] using weak_pair_affine hA.le 0 1
  have hz : ZeroLeft A (fun t => t) :=
    ⟨fun t => t, contDiff_id.contDiffOn.absolutelyContinuousOnInterval, EventuallyEq.rfl, rfl⟩
  simpa only [mul_one] using heq (fun t => t) (fun _ => 1) hv hz

theorem mixed_classical_regularity {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hf : HasWeakDerivative (Ioo 0 A) f g) (hz : ZeroLeft A f) (heq : MixedEquation A μ w f g) :
    ∃ c : ClassicalFlux A μ w f g, c.value 0 = 0 ∧ c.flux A = 0 := by
  obtain ⟨c⟩ := exists_classicalFlux hA hw hp hf (mixedEquation_compact_tests hA heq)
  obtain ⟨F, hF, hFe, h0⟩ := hz
  have hFc : ContinuousOn F (Icc 0 A) := by simpa only [uIcc_of_le hA.le] using hF.continuousOn
  have hi := continuous_representative_unique hA c.value_contDiff.continuousOn hFc
    (c.value_ae.trans hFe.symm)
  exact ⟨c, (hi ⟨le_rfl, hA.le⟩).trans h0, c.right_flux_zero hA (mixedEquation_linear_test hA heq)⟩

end HotSpots.Interval
