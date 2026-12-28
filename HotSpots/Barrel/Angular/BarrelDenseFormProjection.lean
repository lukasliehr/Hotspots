import HotSpots.Barrel.Angular.BarrelGraphDensity

/-! The general angular form projection under the stated smooth-density premise. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hb : Bornology.IsBounded D) (hd : SmoothGraphDensity (W.onBarrel p ho hR))

def angularDenseFormProjection : graph (W.onBarrel p ho hR) →L[ℝ] graph (W.onBarrel p ho hR) :=
  ((angularAmbient hp W ho hR).comp (graph (W.onBarrel p ho hR)).subtypeL).codRestrict _
    (angularAmbient_mem_of_density hp W ho hR hb hd)

theorem angularDenseFormProjection_scalar (u : graph (W.onBarrel p ho hR)) :
    scalarMap (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd u) =
      angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) := rfl

theorem angularDenseFormProjection_gradient (u : graph (W.onBarrel p ho hR)) :
    gradientMap (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd u) =
      angularVectorProjection hp ho hR W.measurable_ennDensity (gradientMap (W.onBarrel p ho hR) u) := rfl

theorem angularDenseFormProjection_idempotent (u : graph (W.onBarrel p ho hR)) :
    angularDenseFormProjection hp W ho hR hb hd (angularDenseFormProjection hp W ho hR hb hd u) =
      angularDenseFormProjection hp W ho hR hb hd u := by
  apply scalarMap_injective (W.onBarrel p ho hR) (domain_open p ho hR)
  simp only [angularDenseFormProjection_scalar]
  exact angularProjection_idempotent hp ho hR W.measurable_ennDensity _

theorem angularDenseFormProjection_energy_orthogonal (u v : graph (W.onBarrel p ho hR)) :
    energy (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd u)
      (v - angularDenseFormProjection hp W ho hR hb hd v) = 0 := by
  rw [energy, map_sub, angularDenseFormProjection_gradient, angularDenseFormProjection_gradient]
  exact angularVectorProjection_orthogonal hp ho hR W.measurable_ennDensity _ _

theorem angularDenseFormProjection_energy_split (u : graph (W.onBarrel p ho hR)) :
    energy (W.onBarrel p ho hR) u u =
      energy (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd u)
        (angularDenseFormProjection hp W ho hR hb hd u) +
      energy (W.onBarrel p ho hR) (u - angularDenseFormProjection hp W ho hR hb hd u)
        (u - angularDenseFormProjection hp W ho hR hb hd u) := by
  simp only [energy, real_inner_self_eq_norm_sq]
  simp only [map_sub, angularDenseFormProjection_gradient]
  exact angularVectorProjection_norm_square_split hp ho hR W.measurable_ennDensity _

theorem angularDenseFormProjection_energy_le (u : graph (W.onBarrel p ho hR)) :
    energy (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd u)
      (angularDenseFormProjection hp W ho hR hb hd u) ≤ energy (W.onBarrel p ho hR) u u := by
  simp only [energy, real_inner_self_eq_norm_sq]
  simp only [angularDenseFormProjection_gradient]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (angularVectorProjection_norm_le hp ho hR W.measurable_ennDensity _) 2

theorem angularDenseFormProjection_norm_le (u : graph (W.onBarrel p ho hR)) :
    ‖angularDenseFormProjection hp W ho hR hb hd u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(angularAmbient hp W ho hR) u.val‖ ^ 2 ≤ ‖u.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    angularAmbient_fst, angularAmbient_snd]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _)
    (angularProjection_norm_le hp ho hR W.measurable_ennDensity _) 2)
    (pow_le_pow_left₀ (norm_nonneg _)
      (angularVectorProjection_norm_le hp ho hR W.measurable_ennDensity _) 2)

end HotSpots.Barrel
