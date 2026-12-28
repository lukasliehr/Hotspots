import HotSpots.Core.TransverseHeat.BallTangentialGreen
import HotSpots.UpperBound.DirichletSmoothGreen
import HotSpots.Heat.Comparison.FormForcedEvolution

/-! The radial-extension Green identity in the actual Neumann form space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric Laplacian
open scoped Topology ContDiff NNReal
namespace HotSpots.RadialProjection
open WeightedSobolev
variable {n : ℕ} {R : ℝ}

theorem tangential_energy (hR : 0 < R) (hbig : 4 ≤ R ^ 2)
    {F : Space n → ℝ} (hF : ContDiff ℝ 2 F)
    (hflux : ∀ z, R / 2 < ‖z‖ → inner ℝ z (gradient F z) = 0)
    (g : ScalarL2 (OrdinaryNeumann.weight (ball (0 : Space n) R)))
    (hg : g =ᵐ[(OrdinaryNeumann.weight (ball (0 : Space n) R)).measure] (Δ F))
    (u : graph (OrdinaryNeumann.weight (ball (0 : Space n) R))) :
    energy (OrdinaryNeumann.weight (ball (0 : Space n) R))
      (Dirichlet.smoothPair isOpen_ball isBounded_ball F (hF.of_le (by norm_num))) u =
      -inner ℝ g (scalarMap (OrdinaryNeumann.weight (ball (0 : Space n) R)) u) := by
  let W := OrdinaryNeumann.weight (ball (0 : Space n) R)
  have hh := tangential_green hR hbig hF hflux (hasH1Gradient W u)
  rw [energy_integral, L2.inner_def, ← integral_neg]
  have hm : W.measure = volume.restrict (ball (0 : Space n) R) := BoundedWeight.one_measure _
  change (∫ x, inner ℝ (gradientMap W (Dirichlet.smoothPair isOpen_ball isBounded_ball F
    (hF.of_le (by norm_num))) x) (gradientMap W u x) ∂W.measure) =
      ∫ x, -inner ℝ (g x) (scalarMap W u x) ∂W.measure
  have hI (k : Space n → ℝ) : (∫ x, k x ∂W.measure) = ∫ x in ball (0 : Space n) R, k x := by rw [hm]
  rw [hI, hI]
  calc
    _ = ∫ x in ball (0 : Space n) R, inner ℝ (gradient F x) (gradientMap W u x) := by
      apply integral_congr_ae
      filter_upwards [W.ae_iff.mp (Dirichlet.smoothPair_gradient isOpen_ball isBounded_ball F (hF.of_le (by norm_num)))] with x hx
      rw [hx]
    _ = ∫ x in ball (0 : Space n) R, -(Δ F) x * scalarMap W u x := hh
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [W.ae_iff.mp hg] with x hx
      simp only [hx, RCLike.inner_apply, conj_trivial]
      ring

end HotSpots.RadialProjection

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem neumannHeat_time_dependent_duhamel (u : ℝ → graph W) (F : ℝ → ScalarL2 W)
    {T : ℝ} (hT : 0 ≤ T) (hF : IntervalIntegrable F volume 0 T)
    (hu : ∀ v : graph W, AbsolutelyContinuousOnInterval (fun r => inner ℝ (scalarMap W (u r)) (scalarMap W v)) 0 T)
    (hweak : ∀ v : graph W, ∀ᵐ r ∂volume, r ∈ uIcc 0 T →
      HasDerivAt (fun t => inner ℝ (scalarMap W (u t)) (scalarMap W v))
        (inner ℝ (F r) (scalarMap W v) - energy W (u r) v) r) :
    scalarMap W (u T) = neumannHeat W hd ho hb hc hn T.toNNReal (scalarMap W (u 0)) +
      ∫ r in (0 : ℝ)..T, neumannHeat W hd ho hb hc hn (T - r).toNNReal (F r) := by
  apply Variational.time_dependent_duhamel (scalarMap W) (convexSpectrum W hd ho hb hc hn)
    (scalarMap_norm_le_one W) u F hT hF hu
  intro v
  simpa only [variational_energy] using hweak v

end HotSpots.WeightedSobolev
