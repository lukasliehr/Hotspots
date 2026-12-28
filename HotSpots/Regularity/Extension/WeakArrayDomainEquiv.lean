import HotSpots.Regularity.Extension.WeakArrayPermutation

/-! Changing only the written name of an equal domain and recording the
order-zero identity of a coordinate permutation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D U : Set (Space d)}

def domainEquiv (h : D = U) (m : ℕ) : graph D m ≃L[ℝ] graph U m :=
  h ▸ ContinuousLinearEquiv.refl ℝ (graph D m)

end HotSpots.WeakArray

namespace HotSpots.WeakArrayPermutation
variable {d m : ℕ} {D U : Set (Space d)}

theorem word_root (e : Fin d ≃ Fin d) : word e (WeakArray.root d m) = WeakArray.root d m := by
  simp only [word, WeakArray.root]
  congr 1
  funext i
  exact Fin.elim0 i

def arrayTo (e : Fin d ≃ Fin d) (h : Rectangles.permute e ⁻¹' D = U) (m : ℕ) :
    WeakArray.graph D m →L[ℝ] WeakArray.graph U m :=
  (WeakArray.domainEquiv h m).toContinuousLinearMap.comp (arrayL e D m)

theorem arrayTo_scalar_ae (e : Fin d ≃ Fin d) (h : Rectangles.permute e ⁻¹' D = U)
    (u : WeakArray.graph D m) :
    WeakArray.scalarMap U m (arrayTo e h m u) =ᵐ[volume.restrict U]
      fun x => WeakArray.scalarMap D m u (Rectangles.permute e x) := by
  subst U
  change (arrayL e D m u).val (WeakArray.root d m) =ᵐ[volume.restrict (Rectangles.permute e ⁻¹' D)] _
  simpa only [word_root] using! arrayL_component_ae e u (WeakArray.root d m)

end HotSpots.WeakArrayPermutation

namespace HotSpots.Orthogonal
variable {d : ℕ} {D U : Set (Space d)}

theorem congr_ae_to (S : Space d ≃ₗᵢ[ℝ] Space d) (h : S ⁻¹' D = U)
    {f g : Space d → ℝ} (he : f =ᵐ[volume.restrict D] g) :
    (fun x => f (S x)) =ᵐ[volume.restrict U] fun x => g (S x) := by
  rw [← h]
  exact congr_ae S he

end HotSpots.Orthogonal
