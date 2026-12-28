import HotSpots.Regularity.Elliptic.ChartEllipticMatrix
import HotSpots.Regularity.BoundaryH2.BoundaryPDEData
import HotSpots.Regularity.BoundaryH2.InteriorPDEData

/-! All local coefficient bounds and ellipticity constants are constructed
from compactness of the closed coordinate box and positivity of the weight. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.SmoothVolumeChart
variable {d n : ℕ}

theorem ellipticMatrix_compact_bounds (T : SmoothVolumeChart d) {w : Space d → ℝ}
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x) {K : Set (Space d)}
    (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ C C₁ κ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 < κ ∧ ∀ x ∈ K,
      ‖T.ellipticMatrix w x‖ ≤ C ∧ ‖fderiv ℝ (T.ellipticMatrix w) x‖ ≤ C₁ ∧
      ∀ z : Space d, κ * ‖z‖ ^ 2 ≤ inner ℝ (T.ellipticMatrix w x z) z := by
  have hA := T.ellipticMatrix_smooth hw
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hc.exists_bound_of_continuousOn (hA.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn T.jacobian_smooth.continuous.continuousOn
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hne (hw.continuous.comp T.homeomorph.continuous).continuousOn
  have hMp : 0 < max M 0 + 1 := by positivity
  refine ⟨max C 0, max C₁ 0, w (T.homeomorph a) / (max M 0 + 1) ^ 2,
    le_max_right _ _, le_max_right _ _, div_pos (hp _) (sq_pos_of_pos hMp), ?_⟩
  intro x hx
  refine ⟨(hC x hx).trans (le_max_left _ _), (hC₁ x hx).trans (le_max_left _ _), ?_⟩
  exact T.ellipticMatrix_elliptic w (hp _) hMp (hmin hx)
    ((hM x hx).trans (by linarith [le_max_left M 0]))

theorem exists_boundary_coefficients (T : SmoothVolumeChart (n + 1))
    {w : Space (n + 1) → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x)
    {R : ℝ} (hR : 0 < R) :
    ∃ A : BoundaryPDE.Coefficients n R, A.matrix = T.ellipticMatrix w := by
  have hc := (Rectangles.box_bounded (fun _ : Fin (n + 1) => -R) (fun _ => R)).isCompact_closure
  have hn : (closure (Rectangles.fullBox (n + 1) R)).Nonempty :=
    ⟨0, subset_closure (by intro i; exact ⟨by simpa using neg_neg_of_pos hR, hR⟩)⟩
  obtain ⟨C, C₁, κ, hC, hC₁, hκ, hb⟩ := T.ellipticMatrix_compact_bounds hw hp hc hn
  have hsub : Rectangles.halfBox n R ⊆ closure (Rectangles.fullBox (n + 1) R) := by
    intro x hx
    apply subset_closure
    intro i
    exact ⟨lt_of_le_of_lt (by unfold Rectangles.halfLower; split_ifs <;> linarith) (hx i).1, (hx i).2⟩
  exact ⟨{
    matrix := T.ellipticMatrix w
    regular := (T.ellipticMatrix_smooth hw).contDiffOn.of_le (by simp)
    bound := C
    derivBound := C₁
    bound_nonneg := hC
    derivBound_nonneg := hC₁
    bounded := fun x hx => (hb x (hsub hx)).1
    deriv_bounded := fun x hx => (hb x (hsub hx)).2.1
    ellipticity := κ
    ellipticity_pos := hκ
    elliptic := fun x hx => (hb x (hsub hx)).2.2 }, rfl⟩

theorem exists_interior_coefficients (T : SmoothVolumeChart (n + 1))
    {w : Space (n + 1) → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x)
    {R : ℝ} (hR : 0 < R) :
    ∃ A : InteriorPDE.Coefficients n R, A.matrix = T.ellipticMatrix w := by
  have hc := (Rectangles.box_bounded (fun _ : Fin (n + 1) => -R) (fun _ => R)).isCompact_closure
  have hn : (closure (Rectangles.fullBox (n + 1) R)).Nonempty :=
    ⟨0, subset_closure (by intro i; exact ⟨by simpa using neg_neg_of_pos hR, hR⟩)⟩
  obtain ⟨C, C₁, κ, hC, hC₁, hκ, hb⟩ := T.ellipticMatrix_compact_bounds hw hp hc hn
  exact ⟨{
    matrix := T.ellipticMatrix w
    regular := (T.ellipticMatrix_smooth hw).contDiffOn.of_le (by simp)
    bound := C
    derivBound := C₁
    bound_nonneg := hC
    derivBound_nonneg := hC₁
    bounded := fun x hx => (hb x (subset_closure hx)).1
    deriv_bounded := fun x hx => (hb x (subset_closure hx)).2.1
    ellipticity := κ
    ellipticity_pos := hκ
    elliptic := fun x hx => (hb x (subset_closure hx)).2.2 }, rfl⟩

end HotSpots.SmoothVolumeChart
