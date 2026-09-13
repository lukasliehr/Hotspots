import HotSpots.Foundations.GaussianInitialLimit
import HotSpots.Foundations.DirichletSmoothGreen
import HotSpots.Foundations.L2OrderEvolution
import HotSpots.Foundations.DirichletHeatDerivative
import HotSpots.Foundations.PositiveGraphEnergy

/-! The actual Dirichlet heat input one is dominated by the Euclidean
Gaussian domain integral. Every positive-part test belongs to the actual
compact-test closure, as supplied by its order ideal property. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HotSpots.Dirichlet
open WeightedSobolev EuclideanHeat

theorem gaussian_domination {d : ℕ} {D : Set (Space d)} (hd : 0 < d)
    (hD : IsBoundedConvexDomain D) {t : ℝ} (ht : 0 < t) :
    letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD.2.2.1.measure_lt_top (μ := volume)⟩
    ∀ᵐ x ∂volume.restrict D,
      0 ≤ heat (OrdinaryNeumann.weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
        t.toNNReal (FiniteMean.oneL2 (OrdinaryNeumann.weight D).measure) x ∧
      heat (OrdinaryNeumann.weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
        t.toNNReal (FiniteMean.oneL2 (OrdinaryNeumann.weight D).measure) x ≤ domainIntegral D t x := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD.2.2.1.measure_lt_top (μ := volume)⟩
  letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD.2.2.1.isCompact_closure
  let W := OrdinaryNeumann.weight D
  let f := FiniteMean.oneL2 W.measure
  let a := heatCurve W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 f
  let a' := heatCurveDerivative W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 f
  let b := domainL2 hD.2.1 hD.2.2.1
  let b' := domainL2TimeDerivative hD.2.1 hD.2.2.1
  let q : ℝ → ScalarL2 W := fun r => a r - b r
  let q' : ℝ → ScalarL2 W := fun r => a' r - b' r
  have hq (r : ℝ) (hr : 0 < r) : HasDerivAt q (q' r) r :=
    (heatCurve_hasDerivAt W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 f hr).sub
      (domainL2_hasDerivAt hD.2.1 hD.2.2.1 hr)
  have he (r : ℝ) (hr : 0 < r) : inner ℝ (Lp.posPart (q r)) (q' r) ≤ 0 := by
    let u := heatCurveLift W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 f r
    let v := domainPair hD.2.1 hD.2.2.1 r hr
    let w : graph W := u.val - v
    let p := positivePart W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 w
    have hs : scalarMap W w = q r := by
      rw [map_sub, heatCurveLift_scalar W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 f hr,
        domainPair_scalar_eq hD.2.1 hD.2.2.1 hr]
    have hpS : scalarMap W p = Lp.posPart (q r) := by
      apply Lp.ext
      filter_upwards [positivePart_scalar W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 w,
        Lp.coeFn_posPart (q r)] with x hx hy
      rw [hx, hs, hy]
    have hp : p ∈ space W := by
      apply positive_sub_mem_space W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
        (positivePart_mem_space W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 u.property)
      filter_upwards [domainPair_scalar hD.2.1 hD.2.2.1 r hr] with x hx
      rw [hx]
      exact domainIntegral_nonneg D hr x
    have ha : inner ℝ (a' r) (scalarMap W p) = -energy W u.val p :=
      heatCurveDerivative_weak W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 f hr ⟨p, hp⟩
    have hb : inner ℝ (b' r) (scalarMap W p) = -energy W v p := by
      have hh := smooth_green hD (f := domainIntegral D r)
        ((domainIntegral_contDiff hD.2.1 hD.2.2.1 hr).of_le (by decide))
        (b' r) (domainL2TimeDerivative_ae hD.2.1 hD.2.2.1 hr) hp
      change energy W p v = -inner ℝ (scalarMap W p) (b' r) at hh
      rw [energy_symm, real_inner_comm (b' r) (scalarMap W p)] at hh
      linarith
    have hw : energy W w p = energy W u.val p - energy W v p := by
      change inner ℝ (gradientMap W (u.val - v)) (gradientMap W p) = _
      rw [map_sub, inner_sub_left]
      rfl
    calc
      _ = inner ℝ (q' r) (scalarMap W p) := by rw [hpS, real_inner_comm]
      _ = -energy W w p := by
        change inner ℝ (a' r - b' r) (scalarMap W p) = _
        rw [inner_sub_left, ha, hb, hw]
        ring
      _ = -energy W p p := by rw [positivePart_energy_pairing W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1]
      _ ≤ 0 := neg_nonpos.mpr (real_inner_self_nonneg)
  have hi : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    simpa only [q, a, b, f, W, sub_self] using
      (heatCurve_tendsto_initial W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 f).sub
        (domainL2_tendsto_one hD.2.1 hD.2.2.1)
  have hle := OrderL2.evolution_nonpositive hq he hi ht
  apply W.ae_iff.mp
  filter_upwards [hle, Lp.coeFn_sub (a t) (b t), domainL2_ae hD.2.1 hD.2.2.1 ht,
    heat_one_bounds W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 t.toNNReal] with x hx hs hb ha
  refine ⟨ha.1, ?_⟩
  change (a t - b t) x ≤ 0 at hx
  rw [hs, Pi.sub_apply, hb] at hx
  exact sub_nonpos.mp hx

end HotSpots.Dirichlet
