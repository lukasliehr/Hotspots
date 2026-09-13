import HotSpots.Foundations.PlaneWaveCalculus
import HotSpots.Foundations.DirichletCoercivity
import HotSpots.Foundations.WeightedLocalGreen

/-! Green's identity on the actual Dirichlet closure and its plane waves. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

def smoothPair (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Space d → ℝ) (hf : ContDiff ℝ 1 f) : graph (OrdinaryNeumann.weight D) :=
  ofHasH1Gradient _ (bounded_contDiff_hasH1Gradient ho hb hf)

theorem smoothPair_scalar (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Space d → ℝ) (hf : ContDiff ℝ 1 f) :
    scalarMap (OrdinaryNeumann.weight D) (smoothPair ho hb f hf) =ᵐ[(OrdinaryNeumann.weight D).measure] f :=
  scalar_ofHasH1Gradient _ _

theorem smoothPair_gradient (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Space d → ℝ) (hf : ContDiff ℝ 1 f) :
    gradientMap (OrdinaryNeumann.weight D) (smoothPair ho hb f hf) =ᵐ[(OrdinaryNeumann.weight D).measure] gradient f :=
  gradient_ofHasH1Gradient _ _

theorem smoothPair_energy_self (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Space d → ℝ) (hf : ContDiff ℝ 1 f) :
    energy (OrdinaryNeumann.weight D) (smoothPair ho hb f hf) (smoothPair ho hb f hf) =
      ∫ x in D, ‖gradient f x‖ ^ 2 := by
  rw [energy_integral]
  have he := smoothPair_gradient ho hb f hf
  have hm : (OrdinaryNeumann.weight D).measure = volume.restrict D := BoundedWeight.one_measure _
  calc
    _ = ∫ x, ‖gradient f x‖ ^ 2 ∂(OrdinaryNeumann.weight D).measure := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    _ = _ := by rw [hm]

theorem smoothPair_scalar_norm_sq (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Space d → ℝ) (hf : ContDiff ℝ 1 f) :
    ‖scalarMap (OrdinaryNeumann.weight D) (smoothPair ho hb f hf)‖ ^ 2 = ∫ x in D, f x ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral]
  have he := smoothPair_scalar ho hb f hf
  have hm : (OrdinaryNeumann.weight D).measure = volume.restrict D := BoundedWeight.one_measure _
  calc
    _ = ∫ x, f x ^ 2 ∂(OrdinaryNeumann.weight D).measure := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    _ = _ := by rw [hm]

theorem smooth_eigen_green (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty) {f : Space d → ℝ} (hf : ContDiff ℝ 2 f)
    (κ : ℝ) (he : ∀ x ∈ D, (Δ f) x = -κ * f x)
    {u : graph (OrdinaryNeumann.weight D)} (hu : u ∈ space (OrdinaryNeumann.weight D)) :
    energy (OrdinaryNeumann.weight D) u (smoothPair ho hb f (hf.of_le (by norm_num))) =
      κ * inner ℝ (scalarMap (OrdinaryNeumann.weight D) u)
        (scalarMap (OrdinaryNeumann.weight D) (smoothPair ho hb f (hf.of_le (by norm_num)))) := by
  let W := OrdinaryNeumann.weight D
  let v := smoothPair ho hb f (hf.of_le (by norm_num))
  let C : Set (graph W) := {u | energy W u v = κ * inner ℝ (scalarMap W u) (scalarMap W v)}
  have hC : IsClosed C := isClosed_eq
    ((gradientMap W).continuous.inner continuous_const)
    (continuous_const.mul ((scalarMap W).continuous.inner continuous_const))
  have hcompact : (compactPairs W : Set (graph W)) ⊆ C := by
    intro z hz
    obtain ⟨F, hF, hFD, hzs⟩ := hz
    letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
    have hh := compact_weighted_green (show IsBoundedConvexDomain D from ⟨hn, ho, hb, hc⟩)
      (show HasH1Gradient D (fun _ => 1) (fun x => -(1 : ℝ) • (0 : Space d)) from
        by simpa using hasH1Gradient_const D 1)
      hf hF hFD (hasH1Gradient W z) (W.ae_iff.mp hzs)
    have hvG := W.ae_iff.mp (smoothPair_gradient ho hb f (hf.of_le (by norm_num)))
    have hvS := W.ae_iff.mp (smoothPair_scalar ho hb f (hf.of_le (by norm_num)))
    change energy W z v = κ * inner ℝ (scalarMap W z) (scalarMap W v)
    rw [energy_integral, L2.inner_def]
    have hmeasure : W.measure = volume.restrict D := BoundedWeight.one_measure _
    have hI (g : Space d → ℝ) : (∫ x, g x ∂W.measure) = ∫ x in D, g x := by rw [hmeasure]
    rw [hI (fun x => inner ℝ (gradientMap W z x) (gradientMap W v x)),
      hI (fun x => inner ℝ (scalarMap W z x) (scalarMap W v x))]
    calc
      _ = ∫ x in D, inner ℝ (gradient f x) (gradientMap W z x) := by
        apply integral_congr_ae
        filter_upwards [hvG] with x hx
        rw [hx, real_inner_comm]
      _ = ∫ x in D, κ * (scalarMap W z x * f x) := by
        calc
          _ = ∫ x in D, (-(Δ f) x) * scalarMap W z x := by simpa using hh
          _ = _ := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
            rw [he x hx]
            ring
      _ = κ * ∫ x in D, inner ℝ (scalarMap W z x) (scalarMap W v x) := by
        rw [integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards [hvS] with x hx
        rw [hx, real_inner_comm]
        rfl
  exact closure_minimal hcompact hC (by
    rw [space_eq_compactPairs_closure _ ho hb] at hu
    exact hu)

end HotSpots.Dirichlet

namespace HotSpots.PlaneWave
open WeightedSobolev Dirichlet
variable {d : ℕ} {D : Set (Space d)}
variable (ho : IsOpen D) (hb : Bornology.IsBounded D)

def cosinePair (ξ : Space d) : graph (OrdinaryNeumann.weight D) :=
  smoothPair ho hb (cosine ξ) ((cosine_contDiff ξ).of_le (by decide))

def sinePair (ξ : Space d) : graph (OrdinaryNeumann.weight D) :=
  smoothPair ho hb (sine ξ) ((sine_contDiff ξ).of_le (by decide))

theorem cosine_green (hc : Convex ℝ D) (hn : D.Nonempty) (ξ : Space d)
    {u : graph (OrdinaryNeumann.weight D)} (hu : u ∈ space (OrdinaryNeumann.weight D)) :
    energy (OrdinaryNeumann.weight D) u (cosinePair ho hb ξ) =
      ‖ξ‖ ^ 2 * inner ℝ (scalarMap (OrdinaryNeumann.weight D) u)
        (scalarMap (OrdinaryNeumann.weight D) (cosinePair ho hb ξ)) :=
  smooth_eigen_green ho hb hc hn ((cosine_contDiff ξ).of_le (by decide)) _
    (fun x _ => cosine_laplacian ξ x) hu

theorem sine_green (hc : Convex ℝ D) (hn : D.Nonempty) (ξ : Space d)
    {u : graph (OrdinaryNeumann.weight D)} (hu : u ∈ space (OrdinaryNeumann.weight D)) :
    energy (OrdinaryNeumann.weight D) u (sinePair ho hb ξ) =
      ‖ξ‖ ^ 2 * inner ℝ (scalarMap (OrdinaryNeumann.weight D) u)
        (scalarMap (OrdinaryNeumann.weight D) (sinePair ho hb ξ)) :=
  smooth_eigen_green ho hb hc hn ((sine_contDiff ξ).of_le (by decide)) _
    (fun x _ => sine_laplacian ξ x) hu

theorem pair_quadratic_sum (ξ : Space d) :
    (energy (OrdinaryNeumann.weight D) (cosinePair ho hb ξ) (cosinePair ho hb ξ) -
      ‖ξ‖ ^ 2 * ‖scalarMap (OrdinaryNeumann.weight D) (cosinePair ho hb ξ)‖ ^ 2) +
    (energy (OrdinaryNeumann.weight D) (sinePair ho hb ξ) (sinePair ho hb ξ) -
      ‖ξ‖ ^ 2 * ‖scalarMap (OrdinaryNeumann.weight D) (sinePair ho hb ξ)‖ ^ 2) = 0 := by
  let c := cosine ξ
  let s := sine ξ
  have hc : ContDiff ℝ 1 c := (cosine_contDiff ξ).of_le (by decide)
  have hs : ContDiff ℝ 1 s := (sine_contDiff ξ).of_le (by decide)
  have hcI := (bounded_contDiff_hasH1Gradient ho hb hc).1.norm.integrable_sq
  have hsI := (bounded_contDiff_hasH1Gradient ho hb hs).1.norm.integrable_sq
  have hcG := (bounded_contDiff_hasH1Gradient ho hb hc).2.1.norm.integrable_sq
  have hsG := (bounded_contDiff_hasH1Gradient ho hb hs).2.1.norm.integrable_sq
  simp only [Real.norm_eq_abs, sq_abs] at hcI hsI
  have hh : (∫ x in D, ‖gradient c x‖ ^ 2) + (∫ x in D, ‖gradient s x‖ ^ 2) =
      ‖ξ‖ ^ 2 * ((∫ x in D, c x ^ 2) + (∫ x in D, s x ^ 2)) := by
    rw [← integral_add hcG hsG, ← integral_add hcI hsI, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only [c, s]
      rw [gradient_square_sum, square_sum, mul_one]
  simp only [cosinePair, sinePair, smoothPair_energy_self, smoothPair_scalar_norm_sq]
  dsimp [c, s] at hh
  linarith

end HotSpots.PlaneWave
