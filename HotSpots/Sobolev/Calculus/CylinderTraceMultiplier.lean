import HotSpots.Sobolev.Calculus.SmoothMultiplier
import HotSpots.Sobolev.Cylinder.CylinderWeightedTrace

/-! The actual endpoint traces commute with ambient continuous multipliers. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)
include hA ho hb hc hn

theorem traceValue_mul_ae_of_continuousOn
    {f g η : Space (n + 1) → ℝ} {G H : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) (hg : HasH1Gradient (domain A B) g H)
    (hη : ContinuousOn η (closure (domain A B)))
    (he : g =ᵐ[volume.restrict (domain A B)] (fun x => η x * f x)) :
    traceValue A right g H =ᵐ[volume.restrict B]
      (fun y => η (point n (endpoint A right, y)) * traceValue A right f G y) := by
  filter_upwards [weak_pair_sections hA ho hb hc hn hf, weak_pair_sections hA ho hb hc hn hg,
    ae_section_eq_of_ae he, ae_restrict_mem ho.measurableSet] with y hfy hgy hey hy
  have hcomp : (fun x => η (point n (x, y)) * Interval.representative hA (sliceGraph A f G y) x)
      =ᵐ[volume.restrict (Ioo 0 A)] (fun x => g (point n (x, y))) := by
    filter_upwards [sliceGraph_representative_ae hA hfy, hey] with x hx hgx
    rw [hx, ← hgx]
  have hηsec : ContinuousOn (fun x : ℝ => η (point n (x, y))) (Icc 0 A) :=
    hη.comp ((point n).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx => point_mem_closure hA hx (subset_closure hy))
  have h := traceValue_eq_of_continuous hA right hgy
    (hηsec.mul (Interval.representative_continuous hA _)) hcomp
  rw [h, traceValue_eq_representative hA right hfy]
  rfl

theorem traceValue_mul_ae {f g η : Space (n + 1) → ℝ} {G H : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) (hg : HasH1Gradient (domain A B) g H)
    (hη : Continuous η) (he : g =ᵐ[volume.restrict (domain A B)] (fun x => η x * f x)) :
    traceValue A right g H =ᵐ[volume.restrict B]
      (fun y => η (point n (endpoint A right, y)) * traceValue A right f G y) :=
  traceValue_mul_ae_of_continuousOn hA ho hb hc hn right hf hg hη.continuousOn he

theorem weightedTrace_mul_of_continuousOn (W : WeightedSobolev.Weight (domain A B))
    (u v : WeightedSobolev.graph W) {η : Space (n + 1) → ℝ}
    (hη : ContinuousOn η (closure (domain A B)))
    (he : WeightedSobolev.scalarMap W v =ᵐ[W.measure]
      (fun z => η z * WeightedSobolev.scalarMap W u z)) :
    weightedTrace hA ho hb hc hn W right v =ᵐ[volume.restrict B]
      (fun y => η (point n (endpoint A right, y)) *
        weightedTrace hA ho hb hc hn W right u y) := by
  have hraw := traceValue_mul_ae_of_continuousOn hA ho hb hc hn right
    (WeightedSobolev.hasH1Gradient W u) (WeightedSobolev.hasH1Gradient W v)
    hη (W.ae_iff.mp he)
  have htarget : (fun y => η (point n (endpoint A right, y)) *
      weightedTrace hA ho hb hc hn W right u y) =ᵐ[volume.restrict B]
      (fun y => η (point n (endpoint A right, y)) *
        traceValue A right (WeightedSobolev.scalarMap W u)
          (WeightedSobolev.gradientMap W u) y) :=
    (weightedTrace_ae hA ho hb hc hn W right u).mono fun y hy =>
      congrArg (η (point n (endpoint A right, y)) * ·) hy
  exact (weightedTrace_ae hA ho hb hc hn W right v).trans (hraw.trans htarget.symm)

theorem weightedTrace_mul (W : WeightedSobolev.Weight (domain A B))
    (u v : WeightedSobolev.graph W) {η : Space (n + 1) → ℝ} (hη : Continuous η)
    (he : WeightedSobolev.scalarMap W v =ᵐ[W.measure] (fun z => η z * WeightedSobolev.scalarMap W u z)) :
    weightedTrace hA ho hb hc hn W right v =ᵐ[volume.restrict B]
      (fun y => η (point n (endpoint A right, y)) * weightedTrace hA ho hb hc hn W right u y) := by
  exact weightedTrace_mul_of_continuousOn hA ho hb hc hn right W u v hη.continuousOn he

theorem weightedTrace_smoothMultiply (W : WeightedSobolev.Weight (domain A B))
    {η : Space (n + 1) → ℝ} {C D : ℝ} (hη : ContDiff ℝ ∞ η)
    (hηb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C) (hηd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D)
    (u : WeightedSobolev.graph W) :
    weightedTrace hA ho hb hc hn W right (WeightedSobolev.smoothMultiply W hη hηb hηd u) =ᵐ[volume.restrict B]
      (fun y => η (point n (endpoint A right, y)) * weightedTrace hA ho hb hc hn W right u y) :=
  weightedTrace_mul hA ho hb hc hn right W u _ hη.continuous
    (WeightedSobolev.smoothMultiply_scalar W hη hηb hηd u)

theorem weightedTrace_smoothMultiply_zero (W : WeightedSobolev.Weight (domain A B))
    {η : Space (n + 1) → ℝ} {C D : ℝ} (hη : ContDiff ℝ ∞ η)
    (hηb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C) (hηd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D)
    (hs : tsupport η ⊆ domain A B) (u : WeightedSobolev.graph W) :
    weightedTrace hA ho hb hc hn W right (WeightedSobolev.smoothMultiply W hη hηb hηd u) = 0 := by
  apply Lp.ext
  filter_upwards [weightedTrace_smoothMultiply hA ho hb hc hn right W hη hηb hηd u,
    Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy hz
  rw [hy, hz, Pi.zero_apply]
  rw [image_eq_zero_of_notMem_tsupport (fun hx => endpoint_not_mem_domain A B right y (hs hx)), zero_mul]

end HotSpots.Cylinder
