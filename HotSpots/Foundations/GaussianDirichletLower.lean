import HotSpots.Foundations.BoundedGaussianInitial
import HotSpots.Foundations.GaussianBarrierL2
import HotSpots.Foundations.DirichletFiniteComparison
import HotSpots.Foundations.DirichletSmoothGreen

/-! Subtracting the explicit ball barrier from the actual bounded-data
Gaussian convolution gives a subsolution below actual Dirichlet heat. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat
open WeightedSobolev

theorem gaussian_minus_barrier_le_dirichlet {d : ℕ} {D : Set (Space d)}
    (hd : 0 < d) (hD : IsBoundedConvexDomain D)
    [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
    {q : Space d → ℝ} [IsFiniteMeasure (dataMeasure D q)]
    (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x)
    (h1 : ∀ᵐ x ∂volume.restrict D, q x ≤ 1)
    (f : ScalarL2 (OrdinaryNeumann.weight D))
    (hf : f =ᵐ[(OrdinaryNeumann.weight D).measure] q)
    {θ R T : ℝ} (hθ : 0 ≤ θ) (hT : 0 < T)
    (hden : ∀ t, t ∈ Ioc 0 T → 0 < 1 - 4 * θ * t)
    (hfrontier : ∀ x ∈ frontier D, ‖x‖ = R) :
    ∀ᵐ x ∂(OrdinaryNeumann.weight D).measure,
      measureIntegral (dataMeasure D q) T x - interiorBarrier d θ R T x ≤
        Dirichlet.heat (OrdinaryNeumann.weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 T.toNNReal f x := by
  let W := OrdinaryNeumann.weight D
  let μ := dataMeasure D q
  let hK := hD.2.2.1.isCompact_closure
  have hμ : ∀ᵐ y ∂μ, y ∈ closure D := dataMeasure_support hD.2.1 q
  let a := measureL2 μ hK hμ hD.2.1 hD.2.2.1
  let a' := measureL2TimeDerivative μ hK hμ hD.2.1 hD.2.2.1
  let b := interiorBarrierL2 hD.2.1 hD.2.2.1 θ R
  let b' := interiorBarrierL2TimeDerivative hD.2.1 hD.2.2.1 θ R
  let g : ℝ → graph W := fun t => if ht : 0 < t then
    measurePair μ hK hμ hD.2.1 hD.2.2.1 t ht - interiorBarrierPair hD.2.1 hD.2.2.1 θ R t else 0
  let g' : ℝ → ScalarL2 W := fun t => a' t - b' t
  have hscalar (t : ℝ) (ht : 0 < t) : scalarMap W (g t) = a t - b t := by
    dsimp only [g]
    rw [dif_pos ht, map_sub, measurePair_scalar_eq μ hK hμ hD.2.1 hD.2.2.1 ht,
      interiorBarrierPair_scalar_eq hD.2.1 hD.2.2.1 θ R]
  have hder (t : ℝ) (ht : t ∈ Ioc 0 T) : HasDerivAt (fun r => scalarMap W (g r)) (g' t) t := by
    have hh := (measureL2_hasDerivAt μ hK hμ hD.2.1 hD.2.2.1 ht.1).sub
      (interiorBarrierL2_hasDerivAt hD.2.1 hD.2.2.1 θ R (hden t ht))
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht.1] with r hr
    exact hscalar r hr
  have hrep (t : ℝ) (ht : t ∈ Ioc 0 T) : scalarMap W (g t) =ᵐ[W.measure]
      (fun x => measureIntegral μ t x - interiorBarrier d θ R t x) := by
    rw [hscalar t ht.1]
    filter_upwards [Lp.coeFn_sub (a t) (b t),
      measureL2_ae μ hK hμ hD.2.1 hD.2.2.1 ht.1,
      interiorBarrierL2_ae hD.2.1 hD.2.2.1 θ R (hden t ht)] with x hs hx hy
    rw [hs, Pi.sub_apply, hx, hy]
  have hboundary (t : ℝ) (ht : t ∈ Ioc 0 T) :
      positivePart W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 (g t) ∈ Dirichlet.space W := by
    have hcont : ContinuousOn (fun x => measureIntegral μ t x - interiorBarrier d θ R t x) (closure D) :=
      ((measureIntegral_contDiff μ hK hμ ht.1).continuous.sub (interiorBarrier_contDiff d θ R t).continuous).continuousOn
    apply Dirichlet.positivePart_mem_of_continuous_boundary W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hcont (hrep t ht)
    intro x hx
    have ha := dataMeasure_gaussian_le_one h1 ht.1 x
    have hb := interiorBarrier_boundary d hθ ht.1.le (hden t ht) (hfrontier x hx)
    exact sub_nonpos.mpr (ha.trans hb)
  have hweak (t : ℝ) (ht : t ∈ Ioc 0 T) (v : Dirichlet.space W)
      (_hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) :
      inner ℝ (g' t) (scalarMap W v.val) + energy W (g t) v.val ≤ 0 := by
    let G := measurePair μ hK hμ hD.2.1 hD.2.2.1 t ht.1
    let B := interiorBarrierPair hD.2.1 hD.2.2.1 θ R t
    have hG := Dirichlet.smooth_green hD
      ((measureIntegral_contDiff μ hK hμ ht.1).of_le (by decide)) (a' t)
      (measureL2TimeDerivative_ae μ hK hμ hD.2.1 hD.2.2.1 ht.1) v.property
    change energy W v.val G = -inner ℝ (scalarMap W v.val) (a' t) at hG
    have hB := Dirichlet.smooth_green hD
      ((interiorBarrier_contDiff d θ R t).of_le (by decide)) (b' t)
      (interiorBarrierL2TimeDerivative_ae hD.2.1 hD.2.2.1 θ R (hden t ht)) v.property
    rw [← interiorBarrierPair_eq hD.2.1 hD.2.2.1 θ R (hden t ht)] at hB
    change energy W v.val B = -inner ℝ (scalarMap W v.val) (b' t) at hB
    have he : energy W (g t) v.val = energy W G v.val - energy W B v.val := by
      simp only [g, dif_pos ht.1, energy, map_sub, inner_sub_left]
      rfl
    change inner ℝ (a' t - b' t) (scalarMap W v.val) + energy W (g t) v.val ≤ 0
    rw [inner_sub_left, he]
    linarith [energy_symm W v.val G, energy_symm W v.val B,
      real_inner_comm (scalarMap W v.val) (a' t), real_inner_comm (scalarMap W v.val) (b' t)]
  have hi : Tendsto (fun t => scalarMap W (g t)) (𝓝[>] 0) (𝓝 (f - b 0)) := by
    have hh := (dataMeasure_L2_initial hD.2.1 hD.2.2.1 hq h0 h1 f hf).sub
      (interiorBarrierL2_initial hD.2.1 hD.2.2.1 θ R)
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hscalar t ht).symm
  have hinit : ∀ᵐ x ∂W.measure, (f - b 0) x ≤ f x := by
    filter_upwards [Lp.coeFn_sub f (b 0), interiorBarrierL2_initial_nonnegative hD.2.1 hD.2.2.1 θ R] with x hs hx
    rw [hs, Pi.sub_apply]
    exact sub_le_self _ hx
  have hf0 : ∀ᵐ x ∂W.measure, 0 ≤ f x := by
    filter_upwards [hf, W.ae_iff.mpr h0] with x hx hy
    rwa [hx]
  have hh := Dirichlet.subsolution_le_heat W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
    g g' (f - b 0) f hT hder hboundary hweak hi hinit hf0
  filter_upwards [hh, hrep T ⟨hT, le_rfl⟩] with x hx he
  rwa [he] at hx

end HotSpots.EuclideanHeat
