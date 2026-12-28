import HotSpots.Regularity.DifferenceQuotients.WeakPartialGraph
import HotSpots.Regularity.DifferenceQuotients.SmoothDifferenceQuotient

/-! The translated compact test identity and its actual strong L2 limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakPartial
variable {d : ℕ} {D : Set (Space d)}

theorem extend_testValue_ae (hD : MeasurableSet D) (φ : Sobolev.Test D) :
    L2Restriction.extend hD rfl (testValue φ) =ᵐ[volume] φ := by
  have ht : ∀ᵐ x ∂volume, x ∈ D → testValue φ x = φ x :=
    (ae_restrict_iff' hD).mp (testValue_ae φ)
  filter_upwards [L2Restriction.extend_ae hD rfl (testValue φ), ht] with x hx ht
  rw [hx]
  by_cases hm : x ∈ D
  · rw [indicator_of_mem hm, ht hm]
  · rw [indicator_of_notMem hm, image_eq_zero_of_notMem_tsupport (fun hh => hm (φ.supported hh))]

theorem extend_testPartial_ae (hD : MeasurableSet D) (φ : Sobolev.Test D) (v : Space d) :
    L2Restriction.extend hD rfl (φ.scalar v) =ᵐ[volume] (fun x => fderiv ℝ φ x v) := by
  have ht : ∀ᵐ x ∂volume, x ∈ D → φ.scalar v x = fderiv ℝ φ x v :=
    (ae_restrict_iff' hD).mp ((test_fderiv_memLp (K := D) φ.smooth φ.compact v).coeFn_toLp)
  filter_upwards [L2Restriction.extend_ae hD rfl (φ.scalar v), ht] with x hx ht
  rw [hx]
  by_cases hm : x ∈ D
  · rw [indicator_of_mem hm, ht hm]
  · rw [indicator_of_notMem hm, fderiv_of_notMem_tsupport ℝ (fun hh => hm (φ.supported hh))]
    rfl

theorem test_difference_tendsto (hD : MeasurableSet D) (φ : Sobolev.Test D) (v : Space d) :
    Tendsto (L2Translation.difference (L2Restriction.extend hD rfl (testValue φ)) v)
      (𝓝[≠] 0) (𝓝 (L2Restriction.extend hD rfl (φ.scalar v))) :=
  L2Translation.smooth_difference_tendsto (φ.smooth.of_le (by simp)) _ _ v
    (extend_testValue_ae hD φ) (extend_testPartial_ae hD φ v)

theorem local_difference_test (hD : MeasurableSet D) (f : L2Translation.Scalar d)
    (φ : Sobolev.Test D) (v : Space d) (h : ℝ) :
    inner ℝ (L2Translation.localDifference D f v h) (testValue φ) =
      -inner ℝ f (L2Translation.difference (L2Restriction.extend hD rfl (testValue φ)) v (-h)) := by
  rw [L2Translation.localDifference, L2Restriction.restrict_inner_extend hD rfl,
    L2Translation.inner_difference]

theorem local_difference_test_tendsto (hD : MeasurableSet D) (f : L2Translation.Scalar d)
    (φ : Sobolev.Test D) (v : Space d) :
    Tendsto (fun h => inner ℝ (L2Translation.localDifference D f v h) (testValue φ))
      (𝓝[≠] 0) (𝓝 (-inner ℝ (L2Restriction.restrict rfl f) (φ.scalar v))) := by
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝 (-0)))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_ne_zero.mpr hh
  have ht := (Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := f))
    ((test_difference_tendsto hD φ v).comp hn)).neg
  rw [L2Restriction.restrict_inner_extend hD rfl]
  apply ht.congr'
  exact Eventually.of_forall fun h => (local_difference_test hD f φ v h).symm

end HotSpots.WeakPartial
