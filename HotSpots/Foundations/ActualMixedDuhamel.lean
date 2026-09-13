import HotSpots.Foundations.SubspaceDuhamel
import HotSpots.Foundations.CylinderNeumannDomination
import HotSpots.Foundations.DirichletNeumannDomination
import HotSpots.Foundations.DirichletHeatIntegral

/-! The Duhamel identities instantiated on both constructed boundary spaces,
in their actual weighted gradient energies. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem mixedInclusion_apply (u : mixedSpace hA ho hb hc hn W) :
    mixedInclusion hA ho hb hc hn W u = scalarMap W u.val := rfl

theorem mixedInclusion_energy (u v : mixedSpace hA ho hb hc hn W) :
    Variational.energy (mixedInclusion hA ho hb hc hn W) u v = energy W u.val v.val :=
  subspace_variational_energy W (mixedSpace hA ho hb hc hn W) u v

theorem mixedHeat_stationary_duhamel (μ : ℝ) (u : mixedSpace hA ho hb hc hn W) (R : ScalarL2 W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = inner ℝ (μ • scalarMap W u.val - R) (scalarMap W v.val))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (μ * t) • mixedHeat hA ho hb hc hn W t.toNNReal (scalarMap W u.val) - scalarMap W u.val =
      ∫ r in (0 : ℝ)..t, Real.exp (μ * r) • mixedHeat hA ho hb hc hn W r.toNNReal R :=
  subspace_stationary_duhamel (d := n + 1) (D := domain A B) W (mixedSpace hA ho hb hc hn W)
    (mixedSpectrum hA ho hb hc hn W)
    (by
      intro i
      exact (mixed_ground_positive hA ho hb hc hn W).le.trans
        (mixedValue_monotone hA ho hb hc hn W (Nat.zero_le i))) μ u R hu ht

theorem mixedHeat_time_dependent_duhamel (u : ℝ → mixedSpace hA ho hb hc hn W) (F : ℝ → ScalarL2 W)
    {T : ℝ} (hT : 0 ≤ T) (hF : IntervalIntegrable F volume 0 T)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      AbsolutelyContinuousOnInterval (fun r => inner ℝ (scalarMap W (u r).val) (scalarMap W v.val)) 0 T)
    (hweak : ∀ v : mixedSpace hA ho hb hc hn W, ∀ᵐ r ∂volume, r ∈ uIcc 0 T →
      HasDerivAt (fun t => inner ℝ (scalarMap W (u t).val) (scalarMap W v.val))
        (inner ℝ (F r) (scalarMap W v.val) - energy W (u r).val v.val) r) :
    scalarMap W (u T).val = mixedHeat hA ho hb hc hn W T.toNNReal (scalarMap W (u 0).val) +
      ∫ r in (0 : ℝ)..T, mixedHeat hA ho hb hc hn W (T - r).toNNReal (F r) :=
  subspace_time_dependent_duhamel (d := n + 1) (D := domain A B) W (mixedSpace hA ho hb hc hn W)
    (mixedSpectrum hA ho hb hc hn W)
    (by
      intro i
      exact (mixed_ground_positive hA ho hb hc hn W).le.trans
        (mixedValue_monotone hA ho hb hc hn W (Nat.zero_le i))) u F hT hF hu hweak

end HotSpots.Cylinder

namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem inclusion_apply (u : space W) : inclusion W u = scalarMap W u.val := rfl

theorem heat_stationary_duhamel (μ : ℝ) (u : space W) (R : ScalarL2 W)
    (hu : ∀ v : space W, energy W u.val v.val = inner ℝ (μ • scalarMap W u.val - R) (scalarMap W v.val))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (μ * t) • heat W hd ho hb hc hn t.toNNReal (scalarMap W u.val) - scalarMap W u.val =
      ∫ r in (0 : ℝ)..t, Real.exp (μ * r) • heat W hd ho hb hc hn r.toNNReal R :=
  subspace_stationary_duhamel (d := d) (D := D) W (space W) (spectrum W hd ho hb hc hn)
    (by intro i; exact value_nonnegative W hd ho hb hc hn i) μ u R hu ht

theorem heat_time_dependent_duhamel (u : ℝ → space W) (F : ℝ → ScalarL2 W)
    {T : ℝ} (hT : 0 ≤ T) (hF : IntervalIntegrable F volume 0 T)
    (hu : ∀ v : space W,
      AbsolutelyContinuousOnInterval (fun r => inner ℝ (scalarMap W (u r).val) (scalarMap W v.val)) 0 T)
    (hweak : ∀ v : space W, ∀ᵐ r ∂volume, r ∈ uIcc 0 T →
      HasDerivAt (fun t => inner ℝ (scalarMap W (u t).val) (scalarMap W v.val))
        (inner ℝ (F r) (scalarMap W v.val) - energy W (u r).val v.val) r) :
    scalarMap W (u T).val = heat W hd ho hb hc hn T.toNNReal (scalarMap W (u 0).val) +
      ∫ r in (0 : ℝ)..T, heat W hd ho hb hc hn (T - r).toNNReal (F r) :=
  subspace_time_dependent_duhamel (d := d) (D := D) W (space W) (spectrum W hd ho hb hc hn)
    (by intro i; exact value_nonnegative W hd ho hb hc hn i) u F hT hF hu hweak

end HotSpots.Dirichlet
