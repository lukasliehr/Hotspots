import HotSpots.Regularity.Elliptic.InteriorTangentSolution
import HotSpots.Regularity.BoundaryH2.InteriorSecondArray

/-! Finite interior Sobolev regularity from the actual H2 estimate and
differentiation in every coordinate, with finitely many intermediate radii. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.InteriorPDE
open Rectangles WeakArray
variable {n : ℕ}

theorem Coefficients.finite_order (m : ℕ) {r R : ℝ} (A : Coefficients n R)
    (hA : ContDiff ℝ ∞ A.matrix) (hr : 0 < r) (hrR : r < R) (z : Solution A)
    (hf : RawOrder (interiorBox n R) m z.f)
    (hG : ∀ i, RawOrder (interiorBox n R) (m + 1) (z.sourceComponent i)) :
    RawOrder (interiorBox n r) (m + 2) z.u := by
  induction m generalizing r R with
  | zero =>
    obtain ⟨C, _, h⟩ := A.second_array hr hrR
    obtain ⟨U, hu, _⟩ := h z
    exact ⟨U, hu⟩
  | succ m ih =>
    let s := (r + R) / 2
    let t := (r + s) / 2
    have hrs : r < s := by dsimp [s]; linarith
    have hsR : s < R := by dsimp [s]; linarith
    have hrt : r < t := by dsimp [t]; linarith
    have hts : t < s := by dsimp [t]; linarith
    have hs : 0 < s := hr.trans hrs
    have ht : 0 < t := hr.trans hrt
    have hsubS : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR.le) (fun _ => hsR.le)
    have hsubrS : interiorBox n r ⊆ interiorBox n s := box_subset (interiorLower_antitone hrs.le) (fun _ => hrs.le)
    have hsubrR : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR.le) (fun _ => hrR.le)
    have hus : RawOrder (interiorBox n s) (m + 2) z.u := ih A hA hs hsR z
      (hf.mono (by omega)) (fun i => (hG i).mono (by omega))
    let zs := z.restrict hs hsR.le
    have hfs : RawOrder (interiorBox n s) (m + 1) zs.f := hf.restrict hsubS
    have hcs (j : Fin (n + 1)) : RawOrder (interiorBox n s) (m + 1) (zs.component j) :=
      hus.partial (interiorBox_open n s) j (z.first_partial hsR.le j)
    have hGs (i : Fin (n + 1)) : RawOrder (interiorBox n s) (m + 2) (zs.sourceComponent i) :=
      (hG i).restrict hsubS
    have hAs : ContDiff ℝ ∞ (A.restrict hsR.le).matrix := hA
    have htan (a : Fin (n + 1)) :
        RawOrder (interiorBox n r) (m + 2) (z.component a) := by
      obtain ⟨w, hw, hwf, hwG⟩ := zs.exists_tangent_solution hAs ht hts hfs hcs hGs a
      have hwA : ContDiff ℝ ∞ ((A.restrict hsR.le).restrict hts.le).matrix := hA
      have hwreg := ih _ hwA hr hrt w hwf hwG
      rw [hw] at hwreg
      exact hwreg
    apply (rawOrder_succ_iff (interiorBox_open n r)).mpr
    exact ⟨(z.weak.restrict hsubrR).1, fun a => ⟨z.component a, z.first_partial hrR.le a, htan a⟩⟩

end HotSpots.InteriorPDE
