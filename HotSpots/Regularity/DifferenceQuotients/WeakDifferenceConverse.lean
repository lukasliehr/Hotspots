import HotSpots.Regularity.DifferenceQuotients.WeakTestDifferenceLimit
import HotSpots.Heat.Approximation.HilbertWeakSubsequence
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum

/-! The bounded-difference converse constructs the derivative by weak Hilbert
extraction and identifies it using actual translated compact tests. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.HilbertWeak
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem norm_le_of_bound {z : ℕ → H} {g : H} {C : ℝ}
    (hg : WeakConverges z g) (hb : ∀ j, ‖z j‖ ≤ C) : ‖g‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg (z 0)).trans (hb 0)
  have hi : inner ℝ g g ≤ C * ‖g‖ := le_of_tendsto (hg g) (Eventually.of_forall fun j =>
    (real_inner_le_norm (z j) g).trans (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg g)))
  rw [real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg g]

end HotSpots.HilbertWeak

namespace HotSpots.WeakPartial
variable {d : ℕ} {D : Set (Space d)}

theorem of_weak_difference_limit (hD : MeasurableSet D)
    (f : L2Translation.Scalar d) (v : Space d) (g : Scalar D)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[≠] 0))
    (hg : HilbertWeak.WeakConverges (fun j => L2Translation.localDifference D f v (h j)) g) :
    HasWeakPartial D v (L2Restriction.restrict (S := D) rfl f) g := by
  apply (pairing_iff _ g v).mpr
  intro φ
  have he := tendsto_nhds_unique (hg (testValue φ))
    ((local_difference_test_tendsto hD f φ v).comp hh)
  linarith only [he]

theorem exists_of_difference_bound {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (Scalar D)) (hD : MeasurableSet D)
    (f : L2Translation.Scalar d) (v : Space d)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[≠] 0))
    {C : ℝ} (hC : ∀ j, ‖L2Translation.localDifference D f v (h j)‖ ≤ C) :
    ∃ g : Scalar D, HasWeakPartial D v (L2Restriction.restrict (S := D) rfl f) g ∧ ‖g‖ ≤ C := by
  obtain ⟨g, ns, hns, hg⟩ := HilbertWeak.exists_weak_subsequence b
    (fun j => L2Translation.localDifference D f v (h j)) hC
  refine ⟨g, ?_, HilbertWeak.norm_le_of_bound hg (fun j => hC (ns j))⟩
  exact of_weak_difference_limit hD f v g (hh.comp hns.tendsto_atTop) hg

theorem exists_on_convex_of_difference_bound
    (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (f : L2Translation.Scalar d) (v : Space d)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[≠] 0))
    {C : ℝ} (hC : ∀ j, ‖L2Translation.localDifference D f v (h j)‖ ≤ C) :
    ∃ g : Scalar D, HasWeakPartial D v (L2Restriction.restrict (S := D) rfl f) g ∧ ‖g‖ ≤ C :=
  exists_of_difference_bound (Sobolev.convexSpectrum hd ho hb hc hn).basis ho.measurableSet f v hh hC

end HotSpots.WeakPartial
