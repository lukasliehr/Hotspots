import HotSpots.Spectrum.Dirichlet.PlaneWaveGreen

/-! Compact Green testing extends to every actual Dirichlet graph pair.
The Laplacian is an L2 representative supplied by the smooth function. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

theorem smooth_green (hD : IsBoundedConvexDomain D) {f : Space d → ℝ}
    (hf : ContDiff ℝ 2 f) (g : ScalarL2 (OrdinaryNeumann.weight D))
    (hg : g =ᵐ[(OrdinaryNeumann.weight D).measure] (Δ f))
    {u : graph (OrdinaryNeumann.weight D)} (hu : u ∈ space (OrdinaryNeumann.weight D)) :
    energy (OrdinaryNeumann.weight D) u
      (smoothPair hD.2.1 hD.2.2.1 f (hf.of_le (by norm_num))) =
      -inner ℝ (scalarMap (OrdinaryNeumann.weight D) u) g := by
  let W := OrdinaryNeumann.weight D
  let v := smoothPair hD.2.1 hD.2.2.1 f (hf.of_le (by norm_num))
  let C : Set (graph W) := {u | energy W u v = -inner ℝ (scalarMap W u) g}
  have hC : IsClosed C := isClosed_eq
    ((gradientMap W).continuous.inner continuous_const)
    (((scalarMap W).continuous.inner continuous_const).neg)
  have hcompact : (compactPairs W : Set (graph W)) ⊆ C := by
    intro z hz
    obtain ⟨F, hF, hFD, hzs⟩ := hz
    letI : IsFiniteMeasure (volume.restrict D) :=
      ⟨by simpa using hD.2.2.1.measure_lt_top (μ := volume)⟩
    have hh := compact_weighted_green hD
      (show HasH1Gradient D (fun _ => 1) (fun x => -(1 : ℝ) • (0 : Space d)) from
        by simpa using hasH1Gradient_const D 1)
      hf hF hFD (hasH1Gradient W z) (W.ae_iff.mp hzs)
    have hvG := W.ae_iff.mp (smoothPair_gradient hD.2.1 hD.2.2.1 f (hf.of_le (by norm_num)))
    change energy W z v = -inner ℝ (scalarMap W z) g
    rw [energy_integral, L2.inner_def, ← integral_neg]
    have hm : W.measure = volume.restrict D := BoundedWeight.one_measure _
    have hI (k : Space d → ℝ) : (∫ x, k x ∂W.measure) = ∫ x in D, k x := by rw [hm]
    rw [hI, hI]
    calc
      _ = ∫ x in D, inner ℝ (gradient f x) (gradientMap W z x) := by
        apply integral_congr_ae
        filter_upwards [hvG] with x hx
        rw [hx, real_inner_comm]
      _ = ∫ x in D, (-(Δ f) x) * scalarMap W z x := by simpa using hh
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [W.ae_iff.mp hg] with x hx
        rw [hx]
        simp only [RCLike.inner_apply, conj_trivial]
        ring
  exact closure_minimal hcompact hC (by
    rw [space_eq_compactPairs_closure _ hD.2.1 hD.2.2.1] at hu
    exact hu)

end HotSpots.Dirichlet
