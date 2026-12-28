import HotSpots.Regularity.Extension.WeakPartialSupportedExtension
import HotSpots.Regularity.Extension.FiniteWeakSupports
import HotSpots.Heat.Approximation.L2RestrictionOperators
import HotSpots.Regularity.DifferenceQuotients.FiniteCutoffOperator

/-! Compact cutoff and extension by zero give an actual bounded linear map
from local finite weak arrays to compactly supported global finite arrays. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {U K : Set (Space d)}

def scalarZeroL (hU : MeasurableSet U) : WeakPartial.Scalar U →L[ℝ] WeakPartial.Scalar (univ : Set (Space d)) :=
  L2Restriction.extendL hU (by simp)

theorem scalarZeroL_ae (hU : MeasurableSet U) (f : WeakPartial.Scalar U) :
    scalarZeroL hU f =ᵐ[volume.restrict univ] U.indicator (f : Space d → ℝ) :=
  L2Restriction.extend_ae hU (by simp) f

def ambientZeroL (hU : MeasurableSet U) (m : ℕ) : Ambient U m →L[ℝ] Ambient (univ : Set (Space d)) m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word d m => WeakPartial.Scalar (univ : Set (Space d)))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun w => (scalarZeroL hU).comp (component U m w))

theorem ambientZeroL_mem (hU : IsOpen U) (hbU : Bornology.IsBounded U) (hK : IsCompact K) (hKU : K ⊆ U)
    (u : graph U m) (hz : ∀ᵐ x ∂volume.restrict U, x ∉ K → scalarMap U m u x = 0) :
    ambientZeroL hU.measurableSet m u.val ∈ graph (univ : Set (Space d)) m := by
  apply (mem_graph_iff _).mpr
  intro w hw i
  exact ((weakPartial u w hw i).extend_compact hU hbU hK hKU (component_zero_off_support hU hK.isClosed u hz w)).congr
    (scalarZeroL_ae hU.measurableSet (u.val w)).symm
    (scalarZeroL_ae hU.measurableSet (u.val (prepend i w hw))).symm

theorem cutoff_scalar_support (hU : IsOpen U) (η : SmoothCutoff.Coefficient d) (u : graph U m) :
    ∀ᵐ x ∂volume.restrict U, x ∉ tsupport η → scalarMap U m (SmoothCutoff.arrayMap hU η u) x = 0 := by
  rw [SmoothCutoff.arrayMap_scalar]
  filter_upwards [SmoothCutoff.multiply_ae η (scalarMap U m u)] with x hx
  intro hn
  rw [hx, image_eq_zero_of_notMem_tsupport hn, zero_mul]

def compactExtension (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (η : SmoothCutoff.Coefficient d) (hs : tsupport η ⊆ U) :
    graph U m →L[ℝ] graph (univ : Set (Space d)) m :=
  ((ambientZeroL hU.measurableSet m).comp ((graph U m).subtypeL.comp (SmoothCutoff.arrayMap hU η))).codRestrict _
    (fun u => ambientZeroL_mem hU hbU η.compact hs (SmoothCutoff.arrayMap hU η u) (cutoff_scalar_support hU η u))

theorem compactExtension_scalar (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (η : SmoothCutoff.Coefficient d) (hs : tsupport η ⊆ U) (u : graph U m) :
    scalarMap univ m (compactExtension hU hbU η hs u) =ᵐ[volume.restrict univ]
      U.indicator (scalarMap U m (SmoothCutoff.arrayMap hU η u) : Space d → ℝ) :=
  scalarZeroL_ae hU.measurableSet _

theorem compactExtension_scalar_inside (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (η : SmoothCutoff.Coefficient d) (hs : tsupport η ⊆ U) (u : graph U m) :
    scalarMap univ m (compactExtension hU hbU η hs u) =ᵐ[volume.restrict U]
      fun x => η x * scalarMap U m u x := by
  have he := ae_restrict_of_ae_restrict_of_subset (subset_univ U) (compactExtension_scalar hU hbU η hs u)
  filter_upwards [he, ae_restrict_mem hU.measurableSet, SmoothCutoff.multiply_ae η (scalarMap U m u)] with x hx hm hmul
  rw [hx, indicator_of_mem hm, SmoothCutoff.arrayMap_scalar, hmul]

theorem compactExtension_scalar_support (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (η : SmoothCutoff.Coefficient d) (hs : tsupport η ⊆ U) (u : graph U m) :
    ∀ᵐ x ∂volume.restrict univ, x ∉ tsupport η → scalarMap univ m (compactExtension hU hbU η hs u) x = 0 := by
  have hz := (ae_restrict_iff' hU.measurableSet).mp (cutoff_scalar_support hU η u)
  have he := compactExtension_scalar hU hbU η hs u
  filter_upwards [he, ae_restrict_of_ae hz] with x hx hzero
  intro hn
  rw [hx]
  by_cases hm : x ∈ U
  · rw [indicator_of_mem hm]
    exact hzero hm hn
  · exact indicator_of_notMem hm _

end HotSpots.WeakArray
