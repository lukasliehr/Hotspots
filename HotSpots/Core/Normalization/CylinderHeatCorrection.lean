import HotSpots.Core.Normalization.CylinderChangedHeat
import HotSpots.Core.Normalization.CylinderHeatSupersolution

/-! A scalar correction absorbs a controlled drift defect of the reference heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.Cylinder
open WeightedSobolev

private theorem correction_nonnegative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P Q S v : H} {ep eq m d : ℝ} (hm : 0 ≤ m)
    (hp : -(d * inner ℝ S v) ≤ inner ℝ P v + ep)
    (hq : 0 ≤ inner ℝ Q v + eq) :
    0 ≤ inner ℝ (P + (m • Q + d • S)) v + (ep + m * eq) := by
  simp only [inner_add_left, real_inner_smul_left]
  nlinarith [mul_nonneg hm hq]

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V W : Weight (domain A B))

theorem mixedHeat_le_corrected_reference (f h : ScalarL2 V) (M M' : ℝ → ℝ)
    (hM : ∀ t, 0 < t → 0 ≤ M t) (hMd : ∀ t, 0 < t → HasDerivAt M (M' t) t)
    (hMc : ContinuousAt M 0) (hM0 : M 0 = 0)
    (hf : ∀ t, 0 < t → ∀ v : mixedSpace hA ho hb hc hn W,
      (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) →
      -(M' t * inner ℝ (scalarMap W (changedHeatLift hA ho hb hc hn V W h t).val) (scalarMap W v.val)) ≤
        inner ℝ (changedHeatDerivative hA ho hb hc hn V W f t) (scalarMap W v.val) +
          energy W (changedHeatLift hA ho hb hc hn V W f t).val v.val)
    (hh : ∀ t, 0 < t → ∀ v : mixedSpace hA ho hb hc hn W,
      (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) →
      0 ≤ inner ℝ (changedHeatDerivative hA ho hb hc hn V W h t) (scalarMap W v.val) +
        energy W (changedHeatLift hA ho hb hc hn V W h t).val v.val)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂W.measure, mixedHeat hA ho hb hc hn W t.toNNReal (V.changeL2 W f) z ≤
      V.changeL2 W (mixedHeat hA ho hb hc hn V t.toNNReal f) z +
        M t * V.changeL2 W (mixedHeat hA ho hb hc hn V t.toNNReal h) z := by
  let p := changedHeatLift hA ho hb hc hn V W f
  let a := changedHeatLift hA ho hb hc hn V W h
  let p' := changedHeatDerivative hA ho hb hc hn V W f
  let a' := changedHeatDerivative hA ho hb hc hn V W h
  let u := fun r => p r + M r • a r
  let u' := fun r => p' r + (M r • a' r + M' r • scalarMap W (a r).val)
  have hscalar (r : ℝ) : scalarMap W (u r).val =
      scalarMap W (p r).val + M r • scalarMap W (a r).val := by
    change scalarMap W ((p r).val + M r • (a r).val) = _
    rw [map_add, map_smul]
  have hd : ∀ r, 0 < r → HasDerivAt (fun s => scalarMap W (u s).val) (u' r) r := by
    intro r hr
    have hp := changedHeatLift_hasDerivAt hA ho hb hc hn V W f hr
    have ha := changedHeatLift_hasDerivAt hA ho hb hc hn V W h hr
    have hh := hp.add ((hMd r hr).smul ha)
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall hscalar
  have hi : Tendsto (fun r => scalarMap W (u r).val) (𝓝[>] 0) (𝓝 (V.changeL2 W f)) := by
    have hm : Tendsto M (𝓝[>] 0) (𝓝 0) := by
      simpa only [hM0] using hMc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hi := (changedHeatLift_tendsto hA ho hb hc hn V W f).add
      (hm.smul (changedHeatLift_tendsto hA ho hb hc hn V W h))
    simp only [zero_smul, add_zero] at hi
    exact hi.congr' (Eventually.of_forall fun r => (hscalar r).symm)
  have hw : ∀ r, 0 < r → ∀ v : mixedSpace hA ho hb hc hn W,
      (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) →
      0 ≤ inner ℝ (u' r) (scalarMap W v.val) + energy W (u r).val v.val := by
    intro r hr v hv
    have hp := hf r hr v hv
    have he : energy W (u r).val v.val = energy W (p r).val v.val + M r * energy W (a r).val v.val := by
      change inner ℝ (gradientMap W ((p r).val + M r • (a r).val)) (gradientMap W v.val) = _
      rw [map_add, map_smul, inner_add_left, real_inner_smul_left]
      rfl
    rw [he]
    exact correction_nonnegative (hM r hr) hp (hh r hr v hv)
  have hbound := mixedHeat_le_supersolution hA ho hb hc hn W (V.changeL2 W f) u u' hd hw hi ht
  rw [hscalar t, changedHeatLift_scalar hA ho hb hc hn V W f ht,
    changedHeatLift_scalar hA ho hb hc hn V W h ht] at hbound
  filter_upwards [hbound,
    Lp.coeFn_add (V.changeL2 W (heatCurve hA ho hb hc hn V f t))
      (M t • V.changeL2 W (heatCurve hA ho hb hc hn V h t)),
    Lp.coeFn_smul (M t) (V.changeL2 W (heatCurve hA ho hb hc hn V h t))] with z hz hadd hsm
  rwa [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul] at hz

end HotSpots.Cylinder
