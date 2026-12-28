import HotSpots.Sobolev.Cylinder.SlabL2Gluing

/-! Adjacent-slab joining as an actual bounded linear L2 operator. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder
variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)}

def l2joinL (hac : a ≤ c) (hcb : c ≤ b) (ho : IsOpen B) :
    (Lp ℝ 2 (volume.restrict (slab a c B)) × Lp ℝ 2 (volume.restrict (slab c b B))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (slab a b B)) :=
  ({ toFun := fun f => l2join hac hcb ho f.1 f.2
     map_add' := fun f g => l2join_add hac hcb ho f.1 g.1 f.2 g.2
     map_smul' := fun t f => l2join_smul hac hcb ho t f.1 f.2 } :
       (Lp ℝ 2 (volume.restrict (slab a c B)) × Lp ℝ 2 (volume.restrict (slab c b B))) →ₗ[ℝ]
         Lp ℝ 2 (volume.restrict (slab a b B))).mkContinuous 2 (fun f => by
    change ‖l2join hac hcb ho f.1 f.2‖ ≤ 2 * ‖f‖
    have hl : ‖f.1‖ ≤ ‖f‖ := norm_fst_le f
    have hr : ‖f.2‖ ≤ ‖f‖ := norm_snd_le f
    have he := l2join_norm_sq hac hcb ho f.1 f.2
    nlinarith [norm_nonneg f, norm_nonneg f.1, norm_nonneg f.2, norm_nonneg (l2join hac hcb ho f.1 f.2)])

theorem l2joinL_apply (hac : a ≤ c) (hcb : c ≤ b) (ho : IsOpen B)
    (fL : Lp ℝ 2 (volume.restrict (slab a c B))) (fR : Lp ℝ 2 (volume.restrict (slab c b B))) :
    l2joinL hac hcb ho (fL, fR) = l2join hac hcb ho fL fR := rfl

end HotSpots.Cylinder
