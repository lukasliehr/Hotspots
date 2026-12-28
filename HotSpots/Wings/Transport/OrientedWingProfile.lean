import HotSpots.Wings.Transport.ActualWingUniformProfile
import HotSpots.Wings.SpectralLimit.WingPointwiseDischarge

/-! The actual oriented first eigenfunction family converges on the full
closed cylinder, with its actual core representative retained. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace HotSpots.Wing
open WeightedSobolev Cylinder WeakTransport

theorem oriented_family_uniform_profile
    {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z) (hV : ConvexOn ℝ univ E)
    {B : ℝ≥0}
    (hb : LipschitzOnWith B
      (fun y : Space n => (radial c m y)⁻¹ • gradient (excessSum c) y)
      (closedBall 0 (2 * Real.sqrt n)))
    (hrad : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      0 ≤ inner ℝ y ((radial c m y)⁻¹ • gradient (excessSum c) y))
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F)
    {lambda0 : ℝ} (hLambda : Tendsto (firstValue hc hm hM hn hE) atTop (𝓝 lambda0)) :
    ∃ (f : ℝ → Space (n + 1) → ℝ) (core phi : Space (n + 1) → ℝ) (L : ℝ≥0),
      let M := fun ell => maxOn (closure (domain n m)) (fun x => |f ell x|)
      let M0 := maxOn (closure (CorePotential.core n)) (fun x => |core x|)
      0 < M0 ∧ ContinuousOn core (closure (CorePotential.core n)) ∧
      scalarMap V u =ᵐ[V.measure] core ∧
      LipschitzOnWith L phi (closure (domain n m)) ∧
      HasProfile m (fun x => core x / M0)
        (fun z y => core (point n (4,
          (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
            (characteristicTime m z) y)) / M0) phi ∧
      TendstoUniformlyOn (fun ell x => f ell x / M ell) phi atTop (closure (domain n m)) ∧
      (∀ᶠ ell : ℝ in atTop,
        Module.finrank ℝ (Variational.formEigenspace
          (scalarMap (weight hc hm hM hn hE ell)) (firstValue hc hm hM hn hE ell)) = 1 ∧
        0 < M ell ∧ ContinuousOn (f ell) (closure (domain n m)) ∧
        scalarMap (weight hc hm hM hn hE ell) (F ell)
          =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
        maxOn (closure (domain n m)) (fun x => f ell x / M ell) = 1 ∧
        (∀ x ∈ closure (domain n m), f ell (reflection n x) = -f ell x) ∧
        (∀ x ∈ Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)),
          0 < f ell x)) := by
  obtain ⟨f, core, L, hM0, hcorecont, hcorerep, hcorelim, hpoint, g, hgeq, hg⟩ :=
    oriented_family_pointwise_normalization hc hm hM hn hE he hV F hO
  let D := closure (domain n m)
  let M := fun ell => maxOn D (fun x => |f ell x|)
  let M0 := maxOn (closure (CorePotential.core n)) (fun x => |core x|)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (domain_bounded n m).isCompact_closure
  have hgood : ∀ᶠ ell : ℝ in atTop,
      IsFormEigenfunction (weight hc hm hM hn hE ell)
        (firstValue hc hm hM hn hE ell) (F ell) ∧
      scalarMap (weight hc hm hM hn hE ell) (F ell)
        =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
      HasH1Gradient (domain n m) (fun x => f ell x / M ell)
        (fun x => (M ell)⁻¹ • gradientMap (weight hc hm hM hn hE ell) (F ell) x) ∧
      LipschitzOnWith L (fun x => f ell x / M ell) D := by
    filter_upwards [hpoint] with ell hp
    rcases hp with ⟨_hsimple, _hodd, _hpos, _hmax, _hM, _hone, _hcont, hrep, hgrad, hLip⟩
    exact ⟨hO.eigen ell, hrep, hgrad, hLip⟩
  have hodd : ∀ᶠ ell : ℝ in atTop, ∀ x ∈ D, f ell (reflection n x) = -f ell x :=
    hpoint.mono fun _ hp => hp.2.1
  have hcompact : IsCompact (closure {v : D →ᵇ ℝ |
      (∀ x, v x ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith L v}) := by
    simpa only [NNReal.coe_one] using CompactLipschitzFamily.compact_closure (X := D) 1 L
  obtain ⟨phi, hLip, hprofile, hlim⟩ := normalized_family_uniform_profile hc hm hM hn hE he
    hb hrad hLambda F hcorelim hodd hgood hcompact hg hgeq
  refine ⟨f, core, phi, L, hM0, hcorecont, hcorerep, hLip, hprofile, hlim, ?_⟩
  filter_upwards [hpoint] with ell hp
  rcases hp with ⟨hsimple, hodd, hpos, _hmax, hM, hone, hcont, hrep, _hgrad, _hLip⟩
  exact ⟨hsimple, hM, hcont, hrep, hone, hodd, hpos⟩

end HotSpots.Wing
