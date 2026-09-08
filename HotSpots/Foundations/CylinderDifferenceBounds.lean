import HotSpots.Foundations.CylinderDifferenceIdentity
import HotSpots.Foundations.L2LocalDifference

/-! Exact axial difference bounds and strong convergence from the actual weak
pair, proved through AC slices, Fubini, Jensen and ambient translation continuity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Cylinder
variable {n : ℕ} {A : ℝ} {B : Set (Space n)}

def axialClass (μ : Measure (Space (n + 1))) (G : Lp (Space (n + 1)) 2 μ) : Lp ℝ 2 μ :=
  ((axial n).comp_memLp' (Lp.memLp G)).toLp (fun x => axial n (G x))

theorem axialClass_ae (μ : Measure (Space (n + 1))) (G : Lp (Space (n + 1)) 2 μ) :
    axialClass μ G =ᵐ[μ] (fun x => axial n (G x)) :=
  ((axial n).comp_memLp' (Lp.memLp G)).coeFn_toLp

theorem local_difference_identity (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (f : L2Translation.Scalar (n + 1))
    (G : Lp (Space (n + 1)) 2 (volume : Measure (Space (n + 1))))
    (hf : HasH1Gradient (domain A B) f G)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    {h : ℝ} (hh : h ≠ 0) (hshift : MapsTo (fun x => x + h) J (Ioo 0 A)) :
    (fun z => (f (z + h • axis n) - f z) / h) =ᵐ[volume.restrict (window J B)]
      (fun z => ∫ θ in (0 : ℝ)..1, axialClass volume G (z + (θ * h) • axis n)) := by
  have he := ac_difference_identity hA ho hb hc hn hf (Lp.stronglyMeasurable f)
    (Lp.stronglyMeasurable G) hJ hsub hh hshift
  exact he.trans (((L2Translation.line_integral_congr (axialClass_ae volume G) (axis n) h).symm).filter_mono
    (ae_mono Measure.restrict_le_self))

theorem local_difference_norm_le (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (f : L2Translation.Scalar (n + 1))
    (G : Lp (Space (n + 1)) 2 (volume : Measure (Space (n + 1))))
    (hf : HasH1Gradient (domain A B) f G)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    {h : ℝ} (hh : h ≠ 0) (hshift : MapsTo (fun x => x + h) J (Ioo 0 A)) :
    ‖L2Translation.localDifference (window J B) f (axis n) h‖ ≤ ‖axialClass volume G‖ :=
  L2Translation.localDifference_norm_le _ f _ _ h
    (local_difference_identity hA ho hb hc hn f G hf hJ hsub hh hshift)

theorem local_difference_tendsto (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (f : L2Translation.Scalar (n + 1))
    (G : Lp (Space (n + 1)) 2 (volume : Measure (Space (n + 1))))
    (hf : HasH1Gradient (domain A B) f G)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    (hshift : ∀ᶠ h : ℝ in 𝓝[≠] 0, MapsTo (fun x => x + h) J (Ioo 0 A)) :
    Tendsto (L2Translation.localDifference (window J B) f (axis n)) (𝓝[≠] 0)
      (𝓝 (L2Restriction.restrict rfl (axialClass volume G))) := by
  apply L2Translation.localDifference_tendsto _ ((hJ.prod ho.measurableSet).preimage
    (coordinate n).continuous.measurable)
  filter_upwards [hshift, self_mem_nhdsWithin] with h hh hnzero
  exact local_difference_identity hA ho hb hc hn f G hf hJ hsub hnzero hh

end HotSpots.Cylinder
