import HotSpots.Regularity.Extension.FiniteZeroExtension
import HotSpots.Regularity.Extension.SmoothTestAlgebra
import HotSpots.Regularity.Extension.WeakArrayRestriction

/-! Compact localization agrees with multiplication globally, preserves data
already supported where the cutoff is one, and preserves actual smoothness. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {U K : Set (Space d)}

theorem compactExtension_scalar_of_ae (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (η : SmoothCutoff.Coefficient d) (hs : tsupport η ⊆ U) (u : graph U m)
    {f : Space d → ℝ} (hf : scalarMap U m u =ᵐ[volume.restrict U] f) :
    scalarMap univ m (compactExtension hU hbU η hs u) =ᵐ[volume.restrict univ] fun x => η x * f x := by
  have hi : scalarMap univ m (compactExtension hU hbU η hs u) =ᵐ[volume.restrict U] fun x => η x * f x := by
    filter_upwards [compactExtension_scalar_inside hU hbU η hs u, hf] with x hx he
    rw [hx, he]
  have hia := (ae_restrict_iff' hU.measurableSet).mp hi
  filter_upwards [compactExtension_scalar hU hbU η hs u, ae_restrict_of_ae hia] with x he hx
  by_cases hm : x ∈ U
  · exact hx hm
  · rw [he, indicator_of_notMem hm, image_eq_zero_of_notMem_tsupport (fun h => hm (hs h)), zero_mul]

theorem compactExtension_smooth (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (η : SmoothCutoff.Coefficient d) (hs : tsupport η ⊆ U) (φ : SmoothWeakArray.Test d) :
    compactExtension hU hbU η hs (SmoothWeakArray.onArray U m φ) =
      SmoothWeakArray.onArray univ m (SmoothWeakArray.mul η φ) :=
  SmoothWeakArray.eq_of_scalar_ae isOpen_univ _ _
    (compactExtension_scalar_of_ae hU hbU η hs _ (SmoothWeakArray.onArray_scalar_ae φ))

theorem compactExtension_supported (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (η : SmoothCutoff.Coefficient d) (hs : tsupport η ⊆ U) (hone : ∀ x ∈ K, η x = 1)
    (u : graph (univ : Set (Space d)) m)
    (hz : ∀ᵐ x ∂volume.restrict univ, x ∉ K → scalarMap univ m u x = 0) :
    compactExtension hU hbU η hs (restrict (subset_univ U) u) = u := by
  apply scalarMap_injective isOpen_univ
  apply Lp.ext
  have hr : scalarMap U m (restrict (subset_univ U) u) =ᵐ[volume.restrict U] scalarMap univ m u :=
    restrict_component_ae (subset_univ U) u (root d m)
  filter_upwards [compactExtension_scalar_of_ae hU hbU η hs _ hr, hz] with x hx hzero
  rw [hx]
  by_cases hm : x ∈ K
  · rw [hone x hm, one_mul]
  · rw [hzero hm, mul_zero]

theorem restrict_trans {D V : Set (Space d)} (hUV : U ⊆ V) (hVD : V ⊆ D) (u : graph D m) :
    restrict hUV (restrict hVD u) = restrict (hUV.trans hVD) u := by
  apply Subtype.ext
  apply PiLp.ext
  intro w
  apply Lp.ext
  filter_upwards [restrict_component_ae hUV (restrict hVD u) w,
    ae_restrict_of_ae_restrict_of_subset hUV (restrict_component_ae hVD u w),
    restrict_component_ae (hUV.trans hVD) u w] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

end HotSpots.WeakArray
