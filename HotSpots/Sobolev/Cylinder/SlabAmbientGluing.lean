import HotSpots.Sobolev.Cylinder.SlabL2Gluing

/-! The norm identity for gluing two pairs of raw L2 components,
separated from all Sobolev graph and trace constraints. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a ≤ c) (hcb : c ≤ b) (ho : IsOpen B)
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem l2join_pair_norm
    (fL : Lp E 2 (volume.restrict (slab a c B))) (fR : Lp E 2 (volume.restrict (slab c b B)))
    (gL : Lp F 2 (volume.restrict (slab a c B))) (gR : Lp F 2 (volume.restrict (slab c b B))) :
    ‖WithLp.toLp 2 (l2join hac hcb ho fL fR, l2join hac hcb ho gL gR)‖ =
      ‖WithLp.toLp 2 (WithLp.toLp 2 (fL,gL), WithLp.toLp 2 (fR,gR))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [WithLp.prod_norm_sq_eq_of_L2]
  change ‖l2join hac hcb ho fL fR‖ ^ 2 + ‖l2join hac hcb ho gL gR‖ ^ 2 =
    (‖fL‖ ^ 2 + ‖gL‖ ^ 2) + (‖fR‖ ^ 2 + ‖gR‖ ^ 2)
  rw [l2join_norm_sq hac hcb ho fL fR, l2join_norm_sq hac hcb ho gL gR]
  ring

end HotSpots.Cylinder
