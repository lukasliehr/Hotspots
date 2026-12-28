import HotSpots.Regularity.DifferenceQuotients.BoundedVolumePullback
import HotSpots.Regularity.DifferenceQuotients.SmoothCoefficientLocalization
import HotSpots.Regularity.DifferenceQuotients.WeakOrderGradient
import HotSpots.Regularity.Extension.FiniteLpSum

/-! Iterating the actual weak chain rule transports all finite orders through
a smooth volume preserving change of coordinates on a bounded open domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

theorem hasOrder_sum {ι : Type*} (ho : IsOpen D) (s : Finset ι)
    (f : ι → WeakPartial.Scalar D) (hf : ∀ i ∈ s, HasOrder D m (f i)) :
    HasOrder D m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasOrder_scalar (0 : graph D m)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasOrder_add ho (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end HotSpots.WeakArray

namespace HotSpots.VolumePullback
variable {d m : ℕ} {O : Set (Space d)}

def scalar (T : Space d ≃ₜ Space d) (hp : MeasurePreserving T volume volume)
    (O : Set (Space d)) : WeakPartial.Scalar O →ₗᵢ[ℝ] WeakPartial.Scalar (T ⁻¹' O) :=
  Lp.compMeasurePreservingₗᵢ ℝ T (preserving_restrict T hp O)

theorem scalar_ae (T : Space d ≃ₜ Space d) (hp : MeasurePreserving T volume volume)
    (f : WeakPartial.Scalar O) :
    scalar T hp O f =ᵐ[volume.restrict (T ⁻¹' O)] fun x => f (T x) :=
  Lp.coeFn_compMeasurePreserving f (preserving_restrict T hp O)

def coordinateCoefficient (T : Space d → Space d) (a i : Fin d) (x : Space d) : ℝ :=
  (fderiv ℝ T x (EuclideanSpace.single a 1)) i

theorem coordinateCoefficient_smooth {T : Space d → Space d} (hT : ContDiff ℝ ∞ T)
    (a i : Fin d) : ContDiff ℝ ∞ (coordinateCoefficient T a i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff.comp
    ((hT.fderiv_right (by simp)).clm_apply contDiff_const)

theorem field_coordinate (T : Space d → Space d) (x G : Space d) (a : Fin d) :
    inner ℝ (field T x G) (EuclideanSpace.single a 1) =
      ∑ i, coordinateCoefficient T a i x * inner ℝ G (EuclideanSpace.single i 1) := by
  rw [field, ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    star_trivial, coordinateCoefficient, EuclideanSpace.single_apply]
  simp [Pi.single_apply, mul_comm]

theorem hasOrder_scalar (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T)
    (hp : MeasurePreserving T volume volume) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    {f : WeakPartial.Scalar O} (hf : WeakArray.HasOrder O m f) :
    WeakArray.HasOrder (T ⁻¹' O) m (scalar T hp O f) := by
  have hs := ho.preimage T.continuous
  have hbs := preimage_bounded T hb
  induction m generalizing f with
  | zero => exact WeakArray.hasOrder_zero _
  | succ m ih =>
    obtain ⟨G, g, hw, hg, hcoord⟩ := WeakArray.exists_gradient ho hf
    apply (WeakArray.hasOrder_succ_iff hs _).mpr
    intro a
    choose ζ hζ using fun i => SmoothCutoff.exists_coefficient hbs (coordinateCoefficient_smooth hT a i)
    let q (i : Fin d) := SmoothCutoff.multiply (T ⁻¹' O) (ζ i) (scalar T hp O (g i))
    have hq (i : Fin d) : WeakArray.HasOrder (T ⁻¹' O) m (q i) :=
      SmoothCutoff.hasOrder_multiply hs (ζ i) _ (ih (hg i))
    have hqa (i : Fin d) : q i =ᵐ[volume.restrict (T ⁻¹' O)]
        fun x => coordinateCoefficient T a i x * inner ℝ (G (T x)) (EuclideanSpace.single i 1) := by
      filter_upwards [SmoothCutoff.multiply_ae (ζ i) (scalar T hp O (g i)), scalar_ae T hp (g i),
        (preserving_restrict T hp O).quasiMeasurePreserving.ae_eq (hcoord i),
        ae_restrict_mem hs.measurableSet] with x hmul hsc hc hx
      change q i x = _
      simp only [Function.comp_def] at hc
      rw [hmul, hsc, hζ i x hx, ← hc]
    refine ⟨∑ i, q i, ?_, WeakArray.hasOrder_sum hs _ q (fun i _ => hq i)⟩
    apply ((weak_bounded T hT hp ho hb hw).weakPartial (EuclideanSpace.single a 1)).congr
      (scalar_ae T hp f).symm
    filter_upwards [l2_sum_ae Finset.univ q, Filter.eventually_all.mpr hqa] with x hsum he
    rw [field_coordinate, hsum]
    exact Finset.sum_congr rfl (fun i _ => (he i).symm)

end HotSpots.VolumePullback
