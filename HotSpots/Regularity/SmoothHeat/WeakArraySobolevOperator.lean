import HotSpots.Regularity.DifferenceQuotients.FirstWeakArrayNorm
import HotSpots.Regularity.Extension.FiniteTruncationOperator

/-! The original H1 graph is a bounded linear image of every actual weak
array of positive order. The scalar class is preserved exactly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

def oneToGraphValue (A : graph D 1) : Sobolev.graph D :=
  Classical.choose (exists_original_graph A)

theorem oneToGraphValue_scalar (A : graph D 1) :
    Sobolev.scalarMap D (oneToGraphValue A) = scalarMap D 1 A :=
  (Classical.choose_spec (exists_original_graph A)).1

theorem oneToGraphValue_norm (A : graph D 1) : ‖oneToGraphValue A‖ = ‖A‖ :=
  (norm_eq_original A (oneToGraphValue A) (oneToGraphValue_scalar A)
    (Classical.choose_spec (exists_original_graph A)).2).symm

def oneToGraph (hD : IsOpen D) : graph D 1 →L[ℝ] Sobolev.graph D :=
  ({ toFun := oneToGraphValue
     map_add' := by
       intro A B
       apply Sobolev.scalarMap_injective hD
       simp only [oneToGraphValue_scalar, map_add]
     map_smul' := by
       intro c A
       apply Sobolev.scalarMap_injective hD
       change Sobolev.scalarMap D (oneToGraphValue (c • A)) =
         Sobolev.scalarMap D (c • oneToGraphValue A)
       simp only [oneToGraphValue_scalar, map_smul] } : graph D 1 →ₗ[ℝ] Sobolev.graph D).mkContinuous 1
         (fun A => by
           change ‖oneToGraphValue A‖ ≤ 1 * ‖A‖
           rw [oneToGraphValue_norm, one_mul])

def toSobolev (hD : IsOpen D) (hm : 1 ≤ m) : graph D m →L[ℝ] Sobolev.graph D :=
  (oneToGraph hD).comp (truncateL hm)

theorem toSobolev_scalar (hD : IsOpen D) (hm : 1 ≤ m) (A : graph D m) :
    Sobolev.scalarMap D (toSobolev hD hm A) = scalarMap D m A :=
  oneToGraphValue_scalar (truncateL hm A)

end HotSpots.WeakArray
