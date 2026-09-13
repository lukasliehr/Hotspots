import HotSpots.Foundations.GaussianBarrierLog

/-! The interior barrier and its derivative in the actual domain L2 and
Sobolev graph spaces. Its initial value is everywhere positive. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)] (θ R : ℝ)

def interiorBarrierL2 (t : ℝ) : ScalarL2 (OrdinaryNeumann.weight D) :=
  closureInput (OrdinaryNeumann.weight D) ho hb (logInteriorBarrierMap θ R (Real.log (1 - 4 * θ * t)))

def interiorBarrierL2TimeDerivative (t : ℝ) : ScalarL2 (OrdinaryNeumann.weight D) :=
  (-4 * θ / (1 - 4 * θ * t)) • closureInput (OrdinaryNeumann.weight D) ho hb
    (logInteriorBarrierDerivativeMap θ R (Real.log (1 - 4 * θ * t)))

theorem interiorBarrierL2_hasDerivAt {t : ℝ} (ht : 0 < 1 - 4 * θ * t) :
    HasDerivAt (interiorBarrierL2 ho hb θ R) (interiorBarrierL2TimeDerivative ho hb θ R t) t := by
  have hv := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (4 * θ))).log ht.ne'
  have hh := ((closureInput (OrdinaryNeumann.weight D) ho hb).hasFDerivAt.comp_hasDerivAt
    (Real.log (1 - 4 * θ * t)) (logInteriorBarrierMap_hasDerivAt θ R (Real.log (1 - 4 * θ * t)))).scomp t hv
  convert hh using 1 <;> first
  | rfl
  | simp only [interiorBarrierL2, interiorBarrierL2TimeDerivative,
      Function.comp_def, Pi.sub_apply, id_eq, mul_one, zero_sub, neg_mul]

theorem interiorBarrierL2_ae {t : ℝ} (ht : 0 < 1 - 4 * θ * t) :
    interiorBarrierL2 ho hb θ R t =ᵐ[(OrdinaryNeumann.weight D).measure] interiorBarrier d θ R t := by
  filter_upwards [closureInput_ae (OrdinaryNeumann.weight D) ho hb
      (logInteriorBarrierMap θ R (Real.log (1 - 4 * θ * t))),
    (OrdinaryNeumann.weight D).ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hx hxD
  rw [interiorBarrierL2, hx, closureExtend_apply _ (subset_closure hxD)]
  exact logInteriorBarrier_eq d θ R ht x

theorem interiorBarrierL2TimeDerivative_ae {t : ℝ} (ht : 0 < 1 - 4 * θ * t) :
    interiorBarrierL2TimeDerivative ho hb θ R t =ᵐ[(OrdinaryNeumann.weight D).measure]
      (Δ (interiorBarrier d θ R t)) := by
  filter_upwards [Lp.coeFn_smul (-4 * θ / (1 - 4 * θ * t))
      (closureInput (OrdinaryNeumann.weight D) ho hb
        (logInteriorBarrierDerivativeMap θ R (Real.log (1 - 4 * θ * t)))),
    closureInput_ae (OrdinaryNeumann.weight D) ho hb
      (logInteriorBarrierDerivativeMap θ R (Real.log (1 - 4 * θ * t))),
    (OrdinaryNeumann.weight D).ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hs hx hxD
  rw [interiorBarrierL2TimeDerivative, hs, Pi.smul_apply, hx, closureExtend_apply _ (subset_closure hxD)]
  exact logInteriorBarrierDerivative_eq d θ R ht x

theorem interiorBarrierL2_initial :
    Tendsto (interiorBarrierL2 ho hb θ R) (𝓝[>] 0) (𝓝 (interiorBarrierL2 ho hb θ R 0)) :=
  (interiorBarrierL2_hasDerivAt ho hb θ R (t := 0) (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem interiorBarrierL2_initial_nonnegative :
    ∀ᵐ x ∂(OrdinaryNeumann.weight D).measure, 0 ≤ interiorBarrierL2 ho hb θ R 0 x := by
  filter_upwards [interiorBarrierL2_ae ho hb θ R (t := 0) (by simp)] with x hx
  rw [hx]
  exact (interiorBarrier_positive d θ R 0 x).le

def interiorBarrierPair (t : ℝ) : graph (OrdinaryNeumann.weight D) :=
  Dirichlet.smoothPair ho hb
    (fun x => logInteriorBarrier d θ R (Real.log (1 - 4 * θ * t), x))
    (((logInteriorBarrier_contDiff d θ R).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))

theorem interiorBarrierPair_scalar_eq (t : ℝ) :
    scalarMap (OrdinaryNeumann.weight D) (interiorBarrierPair ho hb θ R t) = interiorBarrierL2 ho hb θ R t := by
  apply Lp.ext
  filter_upwards [Dirichlet.smoothPair_scalar ho hb
      (fun x => logInteriorBarrier d θ R (Real.log (1 - 4 * θ * t), x))
      (((logInteriorBarrier_contDiff d θ R).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)),
    closureInput_ae (OrdinaryNeumann.weight D) ho hb (logInteriorBarrierMap θ R (Real.log (1 - 4 * θ * t))),
    (OrdinaryNeumann.weight D).ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hs hx hxD
  rw [interiorBarrierPair, hs, interiorBarrierL2, hx, closureExtend_apply _ (subset_closure hxD)]
  rfl

theorem interiorBarrierPair_eq {t : ℝ} (ht : 0 < 1 - 4 * θ * t) :
    interiorBarrierPair ho hb θ R t = Dirichlet.smoothPair ho hb (interiorBarrier d θ R t)
      ((interiorBarrier_contDiff d θ R t).of_le (by simp)) := by
  apply scalarMap_injective (OrdinaryNeumann.weight D) ho
  rw [interiorBarrierPair_scalar_eq]
  exact Lp.ext ((interiorBarrierL2_ae ho hb θ R ht).trans (Dirichlet.smoothPair_scalar ho hb _ _).symm)

end HotSpots.EuclideanHeat
