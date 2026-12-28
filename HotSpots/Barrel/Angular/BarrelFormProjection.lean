import HotSpots.Barrel.Angular.BarrelAngularGraph

/-! The actual angular form projection, its contraction and energy identities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hb : Bornology.IsBounded D) (hc : Convex ℝ (domain p D R)) (hn : (domain p D R).Nonempty)

def angularFormProjection : graph (W.onBarrel p ho hR) →L[ℝ] graph (W.onBarrel p ho hR) :=
  ((angularAmbient hp W ho hR).comp (graph (W.onBarrel p ho hR)).subtypeL).codRestrict _
    (angularAmbient_mem hp W ho hR hb hc hn)

theorem angularFormProjection_scalar (u : graph (W.onBarrel p ho hR)) :
    scalarMap (W.onBarrel p ho hR) (angularFormProjection hp W ho hR hb hc hn u) =
      angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) := rfl

theorem angularFormProjection_gradient (u : graph (W.onBarrel p ho hR)) :
    gradientMap (W.onBarrel p ho hR) (angularFormProjection hp W ho hR hb hc hn u) =
      angularVectorProjection hp ho hR W.measurable_ennDensity (gradientMap (W.onBarrel p ho hR) u) := rfl

theorem angularFormProjection_idempotent (u : graph (W.onBarrel p ho hR)) :
    angularFormProjection hp W ho hR hb hc hn (angularFormProjection hp W ho hR hb hc hn u) =
      angularFormProjection hp W ho hR hb hc hn u := by
  apply scalarMap_injective (W.onBarrel p ho hR) (domain_open p ho hR)
  simp only [angularFormProjection_scalar]
  exact angularProjection_idempotent hp ho hR W.measurable_ennDensity _

theorem angularFormProjection_energy_orthogonal (u v : graph (W.onBarrel p ho hR)) :
    energy (W.onBarrel p ho hR) (angularFormProjection hp W ho hR hb hc hn u)
      (v - angularFormProjection hp W ho hR hb hc hn v) = 0 := by
  rw [energy, map_sub, angularFormProjection_gradient, angularFormProjection_gradient]
  exact angularVectorProjection_orthogonal hp ho hR W.measurable_ennDensity _ _

theorem angularFormProjection_energy_split (u : graph (W.onBarrel p ho hR)) :
    energy (W.onBarrel p ho hR) u u =
      energy (W.onBarrel p ho hR) (angularFormProjection hp W ho hR hb hc hn u)
        (angularFormProjection hp W ho hR hb hc hn u) +
      energy (W.onBarrel p ho hR) (u - angularFormProjection hp W ho hR hb hc hn u)
        (u - angularFormProjection hp W ho hR hb hc hn u) := by
  simp only [energy, real_inner_self_eq_norm_sq]
  simp only [map_sub, angularFormProjection_gradient]
  exact angularVectorProjection_norm_square_split hp ho hR W.measurable_ennDensity _

theorem angularFormProjection_energy_le (u : graph (W.onBarrel p ho hR)) :
    energy (W.onBarrel p ho hR) (angularFormProjection hp W ho hR hb hc hn u)
      (angularFormProjection hp W ho hR hb hc hn u) ≤ energy (W.onBarrel p ho hR) u u := by
  simp only [energy, real_inner_self_eq_norm_sq]
  simp only [angularFormProjection_gradient]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (angularVectorProjection_norm_le hp ho hR W.measurable_ennDensity _) 2

theorem angularFormProjection_norm_le (u : graph (W.onBarrel p ho hR)) :
    ‖angularFormProjection hp W ho hR hb hc hn u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(angularAmbient hp W ho hR) u.val‖ ^ 2 ≤ ‖u.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    angularAmbient_fst, angularAmbient_snd]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _)
    (angularProjection_norm_le hp ho hR W.measurable_ennDensity _) 2)
    (pow_le_pow_left₀ (norm_nonneg _)
      (angularVectorProjection_norm_le hp ho hR W.measurable_ennDensity _) 2)

end HotSpots.Barrel
