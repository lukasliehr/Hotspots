import HotSpots.Core.Interval.IntervalFluxUniqueness

/-! The classical interval equation implies the original weak pair and the
full Neumann or mixed test identity. Endpoint derivatives use `derivWithin`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine.ClassicalFlux

variable {A μ : ℝ} {w f g : ℝ → ℝ}

theorem derivWithin_value (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    {t : ℝ} (ht : t ∈ Icc 0 A) : derivWithin c.value (Icc 0 A) t = c.flux t / w t :=
  (c.value_derivative t ht).derivWithin ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt ht)

theorem flux_eq_weight_derivative (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) {t : ℝ} (ht : t ∈ Icc 0 A) :
    c.flux t = w t * derivWithin c.value (Icc 0 A) t := by
  rw [c.derivWithin_value hA ht, mul_div_cancel₀ _ (hp t ht).ne']

theorem classical_equation (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) {t : ℝ} (ht : t ∈ Icc 0 A) :
    HasDerivWithinAt (fun s => w s * derivWithin c.value (Icc 0 A) s)
      (-μ * (w t * c.value t)) (Icc 0 A) t := by
  exact (c.flux_derivative t ht).congr
    (fun s hs => (c.flux_eq_weight_derivative hA hp hs).symm)
    (c.flux_eq_weight_derivative hA hp ht).symm

theorem neumann_derivatives_zero (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (h0 : c.flux 0 = 0) (hEnd : c.flux A = 0) :
    derivWithin c.value (Icc 0 A) 0 = 0 ∧ derivWithin c.value (Icc 0 A) A = 0 := by
  rw [c.derivWithin_value hA ⟨le_rfl, hA.le⟩, c.derivWithin_value hA ⟨hA.le, le_rfl⟩,
    h0, hEnd, zero_div, zero_div]
  exact ⟨rfl, rfl⟩

theorem hasWeakDerivative (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) :
    HasWeakDerivative (Ioo 0 A) f g := by
  have hdiv := c.flux_contDiff.continuousOn.div hw (fun t ht => (hp t ht).ne')
  have heq : (fun t => c.flux t / w t) =ᵐ[volume.restrict (Ioo 0 A)] g := by
    filter_upwards [c.flux_ae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, mul_div_cancel_left₀ _ (hp t (Ioo_subset_Icc_self htI)).ne']
  have hF : AbsolutelyContinuousOnInterval c.value 0 A := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using (c.value_contDiff.of_le (by norm_num) :
      ContDiffOn ℝ 1 c.value (Icc 0 A))
  have hh := weakDerivative_of_ac hA.le hF
    (continuous_memLp_interval c.value_contDiff.continuousOn)
    ((continuous_memLp_interval hdiv).ae_eq heq)
    ((within_derivative_ae c.value_derivative).trans heq)
  exact hh.congr c.value_ae EventuallyEq.rfl

end HotSpots.RealLine.ClassicalFlux

namespace HotSpots.Interval

open RealLine

theorem mixedEquation_of_classicalFlux {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (c : ClassicalFlux A μ w f g) (hEnd : c.flux A = 0) : MixedEquation A μ w f g := by
  intro v h hv hz
  obtain ⟨V, hV, hVe, hVd⟩ := exists_ac_representative hA hv
  obtain ⟨W, hW, hWe, hW0⟩ := hz
  have hVc : ContinuousOn V (Icc 0 A) := by simpa only [uIcc_of_le hA.le] using hV.continuousOn
  have hWc : ContinuousOn W (Icc 0 A) := by simpa only [uIcc_of_le hA.le] using hW.continuousOn
  have h0 : V 0 = 0 := (continuous_representative_unique hA hVc hWc
    (hVe.trans hWe.symm) ⟨le_rfl, hA.le⟩).trans hW0
  exact c.weak_identity_of_mixed hA hEnd hV h0 hVe (hVd.mono fun _ ht => ht.deriv)

def classicalFluxOfEquation {A μ : ℝ} (hA : 0 < A) (w F : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (hEq : ∀ t ∈ Icc 0 A, HasDerivWithinAt (fun s => w s * derivWithin F (Icc 0 A) s)
      (-μ * (w t * F t)) (Icc 0 A) t) :
    ClassicalFlux A μ w F (derivWithin F (Icc 0 A)) where
  value := F
  flux := fun t => w t * derivWithin F (Icc 0 A) t
  value_contDiff := hF
  flux_contDiff := hw.mul ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hA)).mp hF).2.2
  value_ae := EventuallyEq.rfl
  flux_ae := EventuallyEq.rfl
  value_derivative := by
    intro t ht
    rw [mul_div_cancel_left₀ _ (hp t ht).ne']
    exact ((hF.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  flux_derivative := hEq

theorem classical_neumann_implies_weak {A μ : ℝ} (hA : 0 < A) (w F : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (hEq : ∀ t ∈ Icc 0 A, HasDerivWithinAt (fun s => w s * derivWithin F (Icc 0 A) s)
      (-μ * (w t * F t)) (Icc 0 A) t)
    (h0 : derivWithin F (Icc 0 A) 0 = 0) (hEnd : derivWithin F (Icc 0 A) A = 0) :
    HasWeakDerivative (Ioo 0 A) F (derivWithin F (Icc 0 A)) ∧
      NeumannEquation A μ w F (derivWithin F (Icc 0 A)) := by
  let c := classicalFluxOfEquation hA w F hw hp hF hEq
  refine ⟨c.hasWeakDerivative hA hw.continuousOn hp, ?_⟩
  exact fun v h hv => c.weak_identity_of_neumann hA
    (by change w 0 * _ = 0; rw [h0, mul_zero])
    (by change w A * _ = 0; rw [hEnd, mul_zero]) hv

theorem classical_mixed_implies_weak {A μ : ℝ} (hA : 0 < A) (w F : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (hEq : ∀ t ∈ Icc 0 A, HasDerivWithinAt (fun s => w s * derivWithin F (Icc 0 A) s)
      (-μ * (w t * F t)) (Icc 0 A) t)
    (h0 : F 0 = 0) (hEnd : derivWithin F (Icc 0 A) A = 0) :
    HasWeakDerivative (Ioo 0 A) F (derivWithin F (Icc 0 A)) ∧ ZeroLeft A F ∧
      MixedEquation A μ w F (derivWithin F (Icc 0 A)) := by
  let c := classicalFluxOfEquation hA w F hw hp hF hEq
  refine ⟨c.hasWeakDerivative hA hw.continuousOn hp, ?_,
    mixedEquation_of_classicalFlux hA c (by change w A * _ = 0; rw [hEnd, mul_zero])⟩
  refine ⟨F, ?_, EventuallyEq.rfl, h0⟩
  apply ContDiffOn.absolutelyContinuousOnInterval
  simpa only [uIcc_of_le hA.le] using (hF.of_le (by norm_num) : ContDiffOn ℝ 1 F (Icc 0 A))

end HotSpots.Interval
