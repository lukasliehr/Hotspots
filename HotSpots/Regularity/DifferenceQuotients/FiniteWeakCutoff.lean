import HotSpots.Regularity.DifferenceQuotients.WeakOrderRecursion
import HotSpots.Regularity.DifferenceQuotients.WeakPartialProduct
import HotSpots.Barrel.RadialSpectrum.L2VectorMultiplier

/-! Smooth compact cutoffs act on every finite weak order. The induction uses
the actual first weak product rule at each successive coordinate derivative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.SmoothCutoff
variable {d : ℕ} {D : Set (Space d)}

abbrev Coefficient (d : ℕ) := Sobolev.Test (Set.univ : Set (Space d))

def bound (η : Coefficient d) : ℝ :=
  Classical.choose (η.compact.exists_bound_of_continuous η.smooth.continuous)

theorem norm_le_bound (η : Coefficient d) (x : Space d) : ‖η x‖ ≤ bound η :=
  Classical.choose_spec (η.compact.exists_bound_of_continuous η.smooth.continuous) x

theorem bound_nonneg (η : Coefficient d) : 0 ≤ bound η :=
  (norm_nonneg (η 0)).trans (norm_le_bound η 0)

def multiply (D : Set (Space d)) (η : Coefficient d) : WeakPartial.Scalar D →L[ℝ] WeakPartial.Scalar D :=
  L2VectorMultiplier.map η η.smooth.continuous.aestronglyMeasurable (bound_nonneg η)
    (Eventually.of_forall (norm_le_bound η))

theorem multiply_ae (η : Coefficient d) (f : WeakPartial.Scalar D) :
    multiply D η f =ᵐ[volume.restrict D] (fun x => η x * f x) := by
  simpa only [multiply, smul_eq_mul, mul_comm] using!
    L2VectorMultiplier.map_ae η η.smooth.continuous.aestronglyMeasurable (bound_nonneg η)
      (Eventually.of_forall (norm_le_bound η)) f

theorem multiply_weakPartial (η : Coefficient d) {f g : WeakPartial.Scalar D} {v : Space d}
    (hf : HasWeakPartial D v f g) :
    HasWeakPartial D v (multiply D η f)
      ((multiply D η g + multiply D (η.direction v) f) : WeakPartial.Scalar D) := by
  have hd : ∀ᵐ x ∂volume.restrict D, ‖fderiv ℝ η x v‖ ≤ bound (η.direction v) :=
    Eventually.of_forall (norm_le_bound (η.direction v))
  have hp := hf.smooth_mul η.smooth (Eventually.of_forall (norm_le_bound η)) hd
  apply hp.congr (multiply_ae η f).symm
  have he := (Lp.coeFn_add (multiply D η g) (multiply D (η.direction v) f)).trans
    ((multiply_ae η g).add (multiply_ae (η.direction v) f))
  simpa only [Pi.add_apply, Sobolev.Test.direction_apply] using! he.symm

theorem hasOrder_multiply (ho : IsOpen D) {m : ℕ} (η : Coefficient d)
    (f : WeakPartial.Scalar D) (hf : WeakArray.HasOrder D m f) :
    WeakArray.HasOrder D m (multiply D η f) := by
  induction m generalizing η f with
  | zero => exact WeakArray.hasOrder_zero _
  | succ m ih =>
    apply (WeakArray.hasOrder_succ_iff ho _).mpr
    intro a
    obtain ⟨g, hfg, hg⟩ := (WeakArray.hasOrder_succ_iff ho f).mp hf a
    refine ⟨multiply D η g + multiply D (η.direction (EuclideanSpace.single a 1)) f,
      multiply_weakPartial η hfg, ?_⟩
    exact WeakArray.hasOrder_add ho (ih η g hg)
      (ih (η.direction (EuclideanSpace.single a 1)) f (WeakArray.hasOrder_mono hf (Nat.le_succ m)))

theorem exists_array (ho : IsOpen D) {m : ℕ} (η : Coefficient d) (u : WeakArray.graph D m) :
    ∃ v : WeakArray.graph D m,
      WeakArray.scalarMap D m v = multiply D η (WeakArray.scalarMap D m u) :=
  (WeakArray.hasOrder_iff_array ho _).mp
    (hasOrder_multiply ho η (WeakArray.scalarMap D m u) (WeakArray.hasOrder_scalar u))

end HotSpots.SmoothCutoff
