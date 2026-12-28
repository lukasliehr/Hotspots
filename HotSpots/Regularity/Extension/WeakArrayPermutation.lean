import HotSpots.Regularity.Extension.WeakPartialOrthogonal
import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrays
import HotSpots.Regularity.DifferenceQuotients.CoordinateRectangles

/-! Coordinate permutations transport actual finite arrays by reindexing every
ordered derivative word and pulling back its L2 class. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArrayPermutation
variable {d m : ℕ} {D : Set (Space d)}

def word (e : Fin d ≃ Fin d) (w : WeakArray.Word d m) : WeakArray.Word d m := ⟨w.1, e ∘ w.2⟩

theorem word_prepend (e : Fin d ≃ Fin d) (w : WeakArray.Word d m) (hw : w.1.val < m) (i : Fin d) :
    word e (WeakArray.prepend i w hw) = WeakArray.prepend (e i) (word e w) hw := by
  simp only [word, WeakArray.prepend]
  congr 1
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

def scalar (e : Fin d ≃ Fin d) (D : Set (Space d)) :
    WeakPartial.Scalar D →ₗᵢ[ℝ] WeakPartial.Scalar (Rectangles.permute e ⁻¹' D) :=
  Lp.compMeasurePreservingₗᵢ ℝ (Rectangles.permute e) (Orthogonal.preserving (Rectangles.permute e) D)

theorem scalar_ae (e : Fin d ≃ Fin d) (f : WeakPartial.Scalar D) :
    scalar e D f =ᵐ[volume.restrict (Rectangles.permute e ⁻¹' D)] fun x => f (Rectangles.permute e x) :=
  Lp.coeFn_compMeasurePreserving f (Orthogonal.preserving (Rectangles.permute e) D)

def ambientL (e : Fin d ≃ Fin d) (D : Set (Space d)) (m : ℕ) :
    WeakArray.Ambient D m →L[ℝ] WeakArray.Ambient (Rectangles.permute e ⁻¹' D) m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : WeakArray.Word d m => WeakPartial.Scalar (Rectangles.permute e ⁻¹' D))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun w => (scalar e D).toContinuousLinearMap.comp (WeakArray.component D m (word e w)))

theorem ambientL_apply (e : Fin d ≃ Fin d) (u : WeakArray.Ambient D m) (w : WeakArray.Word d m) :
    ambientL e D m u w = scalar e D (u (word e w)) := rfl

theorem ambientL_mem (e : Fin d ≃ Fin d) (u : WeakArray.graph D m) :
    ambientL e D m u.val ∈ WeakArray.graph (Rectangles.permute e ⁻¹' D) m := by
  apply (WeakArray.mem_graph_iff _).mpr
  intro w hw i
  have h : HasWeakPartial D (Rectangles.permute e (EuclideanSpace.single i 1))
      (u.val (word e w)) (u.val (word e (WeakArray.prepend i w hw))) := by
    rw [Rectangles.permute_single, word_prepend]
    exact WeakArray.weakPartial u (word e w) hw (e i)
  exact (h.orthogonal_pullback (Rectangles.permute e)).congr
    (scalar_ae e (u.val (word e w))).symm (scalar_ae e (u.val (word e (WeakArray.prepend i w hw)))).symm

def arrayL (e : Fin d ≃ Fin d) (D : Set (Space d)) (m : ℕ) :
    WeakArray.graph D m →L[ℝ] WeakArray.graph (Rectangles.permute e ⁻¹' D) m :=
  ((ambientL e D m).comp (WeakArray.graph D m).subtypeL).codRestrict _ (ambientL_mem e)

theorem arrayL_component_ae (e : Fin d ≃ Fin d) (u : WeakArray.graph D m) (w : WeakArray.Word d m) :
    (arrayL e D m u).val w =ᵐ[volume.restrict (Rectangles.permute e ⁻¹' D)]
      fun x => u.val (word e w) (Rectangles.permute e x) := scalar_ae e _

end HotSpots.WeakArrayPermutation
