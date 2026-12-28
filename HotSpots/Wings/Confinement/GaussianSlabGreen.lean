import HotSpots.Wings.Confinement.WeightedSlabFiberGreen
import HotSpots.Sobolev.Cylinder.SlabAxialGreen
import HotSpots.Wings.Confinement.SlabAffine
import HotSpots.Wings.Confinement.GaussianSlabGap

/-! Gaussian axial integration by parts, retaining both actual endpoint traces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem slab_transverse_mem_closure {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    {z : Space (n + 1)} (hz : z ∈ closure (slab a b B)) : (coordinate n z).2 ∈ closure B := by
  have hs : slab a b B ⊆ (fun x => (coordinate n x).2) ⁻¹' closure B :=
    fun _ hx => subset_closure hx.2
  exact closure_minimal hs (isClosed_closure.preimage (coordinate n).continuous.snd) hz

end HotSpots.Cylinder

namespace HotSpots.Wing

open Cylinder WeightedSobolev

def gaussianFiber (ell s r x : ℝ) : ℝ := Real.exp (-ell * (x - s) ^ 2 / (2 * r))

def gaussianDrift {n : ℕ} (ell s : ℝ) (r : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  ell * ((coordinate n z).1 - s) / r (coordinate n z).2

theorem gaussianFiber_smooth (ell s r : ℝ) : ContDiff ℝ 1 (gaussianFiber ell s r) := by
  unfold gaussianFiber
  fun_prop

theorem gaussianFiber_derivative (ell s r x : ℝ) (hr : r ≠ 0) :
    HasDerivAt (gaussianFiber ell s r) (-(ell * (x - s) / r) * gaussianFiber ell s r x) x := by
  convert (((((hasDerivAt_id x).sub_const s).pow 2).const_mul (-ell)).div_const (2 * r)).exp using 1
  · rfl
  · unfold gaussianFiber
    dsimp
    field_simp

theorem gaussian_coefficients_continuousOn {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ell s : ℝ) {r : Space n → ℝ} (hrc : ContinuousOn r (closure B))
    (hr : ∀ y ∈ closure B, 0 < r y) :
    ContinuousOn (slabGaussianDensity ell s r) (closure (slab a b B)) ∧
      ContinuousOn (gaussianDrift ell s r) (closure (slab a b B)) := by
  have hx : ContinuousOn (fun z : Space (n + 1) => (coordinate n z).1 - s)
      (closure (slab a b B)) := ((coordinate n).continuous.fst.sub continuous_const).continuousOn
  have hy : ContinuousOn (fun z : Space (n + 1) => r (coordinate n z).2)
      (closure (slab a b B)) :=
    hrc.comp (coordinate n).continuous.snd.continuousOn (fun _ hz => slab_transverse_mem_closure hz)
  have hp : ∀ z ∈ closure (slab a b B), r (coordinate n z).2 ≠ 0 :=
    fun z hz => (hr _ (slab_transverse_mem_closure hz)).ne'
  refine ⟨Real.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul (hx.pow 2)).div (continuousOn_const.mul hy)
      (fun z hz => mul_ne_zero (by norm_num) (hp z hz))), ?_⟩
  exact (continuousOn_const.mul hx).div hy hp

theorem gaussianSlab_green {n : ℕ} {a b ell s : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) {r : Space n → ℝ} (hrc : ContinuousOn r (closure B))
    (hr : ∀ y ∈ closure B, 0 < r y) (W : Weight (slab a b B))
    (hW : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (slab a b B)] slabGaussianDensity ell s r)
    (u : graph W) :
    (∫ z, axial n (gradientMap W u z) ∂W.measure) =
      (∫ y in B, weightedSlabTrace hab ho hb hc hn true W u y * gaussianFiber ell s (r y) b) -
      (∫ y in B, weightedSlabTrace hab ho hb hc hn false W u y * gaussianFiber ell s (r y) a) +
      ∫ z, gaussianDrift ell s r z * scalarMap W u z ∂W.measure := by
  let w := slabGaussianDensity ell s r
  let d := gaussianDrift ell s r
  have hcoeff := gaussian_coefficients_continuousOn (a := a) (b := b) ell s hrc hr
  have hw2 := memLp_of_continuousOn_closure (slab_open ho) (slab_bounded hb) hcoeff.1
  have hdw2 := memLp_of_continuousOn_closure (slab_open ho) (slab_bounded hb)
    (hcoeff.2.mul hcoeff.1).neg
  have hpair := WeightedSobolev.hasH1Gradient W u
  have hF : IntegrableOn (fun z => axial n (gradientMap W u z) * w z) (slab a b B) :=
    ((axial n).comp_memLp' hpair.2.1).integrable_mul hw2
  have hG : IntegrableOn (fun z => scalarMap W u z * (-(d z * w z))) (slab a b B) :=
    hpair.1.integrable_mul hdw2
  have hboundary (t : ℝ) : MemLp (fun y => gaussianFiber ell s (r y) t) 2 (volume.restrict B) := by
    apply memLp_of_continuousOn_closure ho hb
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.div
      (continuousOn_const.mul hrc) (fun y hy => mul_ne_zero (by norm_num) (hr y hy).ne'))
  have he := integrate_slab_fiber_identity hF hG
    ((Lp.memLp (weightedSlabTrace hab ho hb hc hn false W u)).integrable_mul (hboundary a))
    ((Lp.memLp (weightedSlabTrace hab ho hb hc hn true W u)).integrable_mul (hboundary b))
  have hformula : (∫ z in slab a b B, axial n (gradientMap W u z) * w z) =
      (∫ y in B, weightedSlabTrace hab ho hb hc hn true W u y * gaussianFiber ell s (r y) b) -
      (∫ y in B, weightedSlabTrace hab ho hb hc hn false W u y * gaussianFiber ell s (r y) a) -
      ∫ z in slab a b B, scalarMap W u z * (-(d z * w z)) := by
    apply he
    filter_upwards [weightedSlabTrace_all_fiber_green hab ho hb hc hn W u,
      ae_restrict_mem ho.measurableSet] with y hy hyB
    have h := hy (gaussianFiber ell s (r y)) (gaussianFiber_smooth ell s (r y))
    have hd (x : ℝ) : deriv (gaussianFiber ell s (r y)) x =
        -(ell * (x - s) / r y) * gaussianFiber ell s (r y) x :=
      (gaussianFiber_derivative ell s (r y) x (hr y (subset_closure hyB)).ne').deriv
    simpa only [hd, w, d, slabGaussianDensity, gaussianDrift, coordinate_point,
      gaussianFiber, neg_mul, Pi.mul_apply] using h
  rw [W.integral_real_density hW, W.integral_real_density hW]
  simp only [smul_eq_mul]
  have hleft : (∫ z in slab a b B, slabGaussianDensity ell s r z * axial n (gradientMap W u z)) =
      ∫ z in slab a b B, axial n (gradientMap W u z) * w z := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => mul_comm _ _
  have hright : (∫ z in slab a b B, scalarMap W u z * (-(d z * w z))) =
      -(∫ z in slab a b B, slabGaussianDensity ell s r z * (gaussianDrift ell s r z * scalarMap W u z)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by dsimp [w, d]; ring
  rw [hleft, hformula, hright, sub_neg_eq_add]

end HotSpots.Wing
