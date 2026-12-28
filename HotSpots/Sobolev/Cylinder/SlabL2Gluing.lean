import HotSpots.Sobolev.Cylinder.CylinderPiecewiseGluing

/-! Actual L2 classes on adjacent slabs glue linearly, with exact
orthogonal norm and inner-product sum identities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a ≤ c) (hcb : c ≤ b) (ho : IsOpen B)

include hac hcb in
theorem slab_ae_of_halves {P : Space (n + 1) → Prop}
    (hl : ∀ᵐ z ∂volume.restrict (slab a c B), P z)
    (hr : ∀ᵐ z ∂volume.restrict (slab c b B), P z) :
    ∀ᵐ z ∂volume.restrict (slab a b B), P z := by
  rw [slab_measure_split hac hcb B, ae_add_measure_iff]
  exact ⟨hl, hr⟩

variable {E : Type*} [NormedAddCommGroup E]

include hac hcb ho in
theorem joinAt_memLp {fL fR f0 : Space (n + 1) → E}
    (hl : MemLp fL 2 (volume.restrict (slab a c B)))
    (hr : MemLp fR 2 (volume.restrict (slab c b B))) :
    MemLp (joinAt c fL fR f0) 2 (volume.restrict (slab a b B)) :=
  slab_memLp_of_halves hac hcb
    (hl.ae_eq (joinAt_left_ae ho fL fR f0).symm)
    (hr.ae_eq (joinAt_right_ae ho fL fR f0).symm)

def l2join (fL : Lp E 2 (volume.restrict (slab a c B))) (fR : Lp E 2 (volume.restrict (slab c b B))) :
    Lp E 2 (volume.restrict (slab a b B)) :=
  (joinAt_memLp hac hcb ho (f0 := fun _ => 0) (Lp.memLp fL) (Lp.memLp fR)).toLp (joinAt c fL fR (fun _ => 0))

theorem l2join_ae (fL : Lp E 2 (volume.restrict (slab a c B))) (fR : Lp E 2 (volume.restrict (slab c b B))) :
    l2join hac hcb ho fL fR =ᵐ[volume.restrict (slab a b B)] joinAt c fL fR (fun _ => 0) :=
  (joinAt_memLp hac hcb ho (f0 := fun _ => 0) (Lp.memLp fL) (Lp.memLp fR)).coeFn_toLp

theorem l2join_left_ae (fL : Lp E 2 (volume.restrict (slab a c B))) (fR : Lp E 2 (volume.restrict (slab c b B))) :
    l2join hac hcb ho fL fR =ᵐ[volume.restrict (slab a c B)] fL :=
  ((l2join_ae hac hcb ho fL fR).filter_mono
    (ae_mono (Measure.restrict_mono (slab_mono le_rfl hcb) le_rfl))).trans (joinAt_left_ae ho _ _ _)

theorem l2join_right_ae (fL : Lp E 2 (volume.restrict (slab a c B))) (fR : Lp E 2 (volume.restrict (slab c b B))) :
    l2join hac hcb ho fL fR =ᵐ[volume.restrict (slab c b B)] fR :=
  ((l2join_ae hac hcb ho fL fR).filter_mono
    (ae_mono (Measure.restrict_mono (slab_mono hac le_rfl) le_rfl))).trans (joinAt_right_ae ho _ _ _)

theorem l2join_eq_of_restrictions (fL : Lp E 2 (volume.restrict (slab a c B)))
    (fR : Lp E 2 (volume.restrict (slab c b B))) (f : Lp E 2 (volume.restrict (slab a b B)))
    (hl : fL =ᵐ[volume.restrict (slab a c B)] f) (hr : fR =ᵐ[volume.restrict (slab c b B)] f) :
    l2join hac hcb ho fL fR = f :=
  Lp.ext (slab_ae_of_halves hac hcb ((l2join_left_ae hac hcb ho fL fR).trans hl)
    ((l2join_right_ae hac hcb ho fL fR).trans hr))

theorem l2join_add
    (fL gL : Lp E 2 (volume.restrict (slab a c B))) (fR gR : Lp E 2 (volume.restrict (slab c b B))) :
    l2join hac hcb ho (fL + gL) (fR + gR) = l2join hac hcb ho fL fR + l2join hac hcb ho gL gR := by
  apply Lp.ext
  apply slab_ae_of_halves hac hcb
  · filter_upwards [l2join_left_ae hac hcb ho (fL+gL) (fR+gR), Lp.coeFn_add fL gL,
      l2join_left_ae hac hcb ho fL fR, l2join_left_ae hac hcb ho gL gR,
      (Lp.coeFn_add (l2join hac hcb ho fL fR) (l2join hac hcb ho gL gR)).filter_mono
        (ae_mono (Measure.restrict_mono (slab_mono le_rfl hcb) le_rfl))] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₅, Pi.add_apply, Pi.add_apply, h₃, h₄]
  · filter_upwards [l2join_right_ae hac hcb ho (fL+gL) (fR+gR), Lp.coeFn_add fR gR,
      l2join_right_ae hac hcb ho fL fR, l2join_right_ae hac hcb ho gL gR,
      (Lp.coeFn_add (l2join hac hcb ho fL fR) (l2join hac hcb ho gL gR)).filter_mono
        (ae_mono (Measure.restrict_mono (slab_mono hac le_rfl) le_rfl))] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₅, Pi.add_apply, Pi.add_apply, h₃, h₄]

section
variable [NormedSpace ℝ E]

theorem l2join_smul (r : ℝ) (fL : Lp E 2 (volume.restrict (slab a c B)))
    (fR : Lp E 2 (volume.restrict (slab c b B))) :
    l2join hac hcb ho (r • fL) (r • fR) = r • l2join hac hcb ho fL fR := by
  apply Lp.ext
  apply slab_ae_of_halves hac hcb
  · filter_upwards [l2join_left_ae hac hcb ho (r • fL) (r • fR), Lp.coeFn_smul r fL,
      l2join_left_ae hac hcb ho fL fR,
      (Lp.coeFn_smul r (l2join hac hcb ho fL fR)).filter_mono
        (ae_mono (Measure.restrict_mono (slab_mono le_rfl hcb) le_rfl))] with z h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄, Pi.smul_apply, Pi.smul_apply, h₃]
  · filter_upwards [l2join_right_ae hac hcb ho (r • fL) (r • fR), Lp.coeFn_smul r fR,
      l2join_right_ae hac hcb ho fL fR,
      (Lp.coeFn_smul r (l2join hac hcb ho fL fR)).filter_mono
        (ae_mono (Measure.restrict_mono (slab_mono hac le_rfl) le_rfl))] with z h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄, Pi.smul_apply, Pi.smul_apply, h₃]

end

variable [InnerProductSpace ℝ E]

theorem l2join_inner
    (fL gL : Lp E 2 (volume.restrict (slab a c B))) (fR gR : Lp E 2 (volume.restrict (slab c b B))) :
    inner ℝ (l2join hac hcb ho fL fR) (l2join hac hcb ho gL gR) = inner ℝ fL gL + inner ℝ fR gR := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (l2join hac hcb ho fL fR) (l2join hac hcb ho gL gR)
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    slab_integral_split hac hcb (f := fun z => inner ℝ (l2join hac hcb ho fL fR z) (l2join hac hcb ho gL gR z))
      (hi.mono_measure (Measure.restrict_mono (slab_mono le_rfl hcb) le_rfl))
      (hi.mono_measure (Measure.restrict_mono (slab_mono hac le_rfl) le_rfl))]
  congr 1
  · apply integral_congr_ae
    filter_upwards [l2join_left_ae hac hcb ho fL fR, l2join_left_ae hac hcb ho gL gR] with z hz hw
    rw [hz, hw]
  · apply integral_congr_ae
    filter_upwards [l2join_right_ae hac hcb ho fL fR, l2join_right_ae hac hcb ho gL gR] with z hz hw
    rw [hz, hw]

theorem l2join_norm_sq (fL : Lp E 2 (volume.restrict (slab a c B)))
    (fR : Lp E 2 (volume.restrict (slab c b B))) :
    ‖l2join hac hcb ho fL fR‖ ^ 2 = ‖fL‖ ^ 2 + ‖fR‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using l2join_inner hac hcb ho fL fL fR fR

end HotSpots.Cylinder
