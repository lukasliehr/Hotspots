import HotSpots.Sobolev.Calculus.LocalC1Multiplier
import HotSpots.Sobolev.Calculus.CylinderTraceMultiplier
import HotSpots.Spectrum.Forms.CylinderMixedSpace

/-! Bounded C1 multipliers preserve the actual mixed graph and entrance trace. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))
  {η : Space (n + 1) → ℝ} {C D : ℝ}
  (hη : ContDiffOn ℝ 1 η (domain A B))
  (hηb : ∀ᵐ z ∂W.measure, ‖η z‖ ≤ C) (hηd : ∀ᵐ z ∂W.measure, ‖gradient η z‖ ≤ D)

def c1Multiply (u : graph W) : graph W :=
  ofHasH1Gradient W ((hasH1Gradient W u).c1_mul (domain_open ho) (domain_bounded hb)
    (domain_convex hc) (domain_nonempty hA hn) hη (W.ae_iff.mp hηb) (W.ae_iff.mp hηd))

theorem c1Multiply_scalar (u : graph W) :
    scalarMap W (c1Multiply hA ho hb hc hn W hη hηb hηd u) =ᵐ[W.measure]
      (fun z => η z * scalarMap W u z) := scalar_ofHasH1Gradient W _

theorem c1Multiply_gradient (u : graph W) :
    gradientMap W (c1Multiply hA ho hb hc hn W hη hηb hηd u) =ᵐ[W.measure]
      (fun z => η z • gradientMap W u z + scalarMap W u z • gradient η z) := gradient_ofHasH1Gradient W _

theorem c1Multiply_trace (hηc : ContinuousOn η (closure (domain A B))) (right : Bool) (u : graph W) :
    weightedTrace hA ho hb hc hn W right (c1Multiply hA ho hb hc hn W hη hηb hηd u) =ᵐ[volume.restrict B]
      (fun y => η (point n (endpoint A right, y)) * weightedTrace hA ho hb hc hn W right u y) :=
  weightedTrace_mul_of_continuousOn hA ho hb hc hn right W u _ hηc
    (c1Multiply_scalar hA ho hb hc hn W hη hηb hηd u)

def c1MultiplyMixed (hηc : ContinuousOn η (closure (domain A B))) (u : mixedSpace hA ho hb hc hn W) :
    mixedSpace hA ho hb hc hn W := by
  refine ⟨c1Multiply hA ho hb hc hn W hη hηb hηd u.val, ?_⟩
  apply (mem_mixedSpace hA ho hb hc hn W _).mpr
  apply Lp.ext
  have hz := (mem_mixedSpace hA ho hb hc hn W _).mp u.property
  filter_upwards [c1Multiply_trace hA ho hb hc hn W hη hηb hηd hηc false u.val,
    Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy hzero
  rw [hy, hz, hzero]
  simp

end HotSpots.Cylinder
