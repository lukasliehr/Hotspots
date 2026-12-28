import HotSpots.Heat.Approximation.InnerDomainResolvent
import HotSpots.Heat.Approximation.UniformNeumannEuler
import HotSpots.Heat.Approximation.L2CompressedOperator
import HotSpots.Heat.Approximation.OperatorPowerLimits

/-! Actual inner-domain resolvents and heat outputs on the fixed base L2 space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.InnerDomain
open WeightedSobolev

variable {d : ℕ} {D U : Set (Space d)} (W : Weight D)

def extendedStep (hU : MeasurableSet U) (hUD : U ⊆ D) (h : ℝ) (hh : 0 < h) :
    ScalarL2 W →L[ℝ] ScalarL2 W :=
  L2Restriction.compressed hU (W.measure_restrictDomain hUD hU)
    (neumannStep (W.restrictDomain hUD) h hh)

theorem extendedStep_apply (hU : MeasurableSet U) (hUD : U ⊆ D) (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    extendedStep W hU hUD h hh f = (restrictedZeroStep W hU hUD h hh f).fst := rfl

theorem extendedStep_opNorm (hU : MeasurableSet U) (hUD : U ⊆ D) (h : ℝ) (hh : 0 < h) :
    ‖extendedStep W hU hUD h hh‖ ≤ 1 :=
  (L2Restriction.compressed_opNorm_le hU (W.measure_restrictDomain hUD hU) _).trans
    (Variational.stepResolvent_norm_le_one _ _ h hh)

theorem extendedStep_strong_tendsto (hd : 0 < d) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    {A : ℕ → Set (Space d)} (hA : ∀ j, IsOpen (A j)) (hAD : ∀ j, A j ⊆ D)
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ A j)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    Tendsto (fun j => extendedStep W (hA j).measurableSet (hAD j) h hh f) atTop
      (𝓝 (neumannStep W h hh f)) := by
  have ht := actual_inner_resolvent_convergence W hd ho hb hc hn hA hAD hinner h hh f
  have hs : Tendsto (fun j => ‖extendedStep W (hA j).measurableSet (hAD j) h hh f -
      neumannStep W h hh f‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (fun j => ?_) ht
    change ‖(restrictedZeroStep W (hA j).measurableSet (hAD j) h hh f).fst -
      scalarMap W (neumannStepLift W h hh f)‖ ^ 2 ≤ _
    exact le_add_of_nonneg_right (mul_nonneg hh.le (sq_nonneg _))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hs

def extendedHeat (hd : 0 < d) (hU : IsOpen U) (hUD : U ⊆ D)
    (hb : Bornology.IsBounded U) (hc : Convex ℝ U) (hn : U.Nonempty) (t : ℝ≥0) :
    ScalarL2 W →L[ℝ] ScalarL2 W :=
  L2Restriction.compressed hU.measurableSet (W.measure_restrictDomain hUD hU.measurableSet)
    (neumannHeat (W.restrictDomain hUD) hd hU hb hc hn t)

theorem extendedHeat_ae (hd : 0 < d) (hU : IsOpen U) (hUD : U ⊆ D)
    (hb : Bornology.IsBounded U) (hc : Convex ℝ U) (hn : U.Nonempty) (t : ℝ≥0) (f : ScalarL2 W) :
    extendedHeat W hd hU hUD hb hc hn t f =ᵐ[W.measure]
      U.indicator (neumannHeat (W.restrictDomain hUD) hd hU hb hc hn t
        (L2Restriction.restrict (W.measure_restrictDomain hUD hU.measurableSet) f)) :=
  L2Restriction.extend_ae hU.measurableSet (W.measure_restrictDomain hUD hU.measurableSet) _

theorem extendedHeat_uniform_euler (hd : 0 < d) (hU : IsOpen U) (hUD : U ⊆ D)
    (hb : Bornology.IsBounded U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (t : ℝ≥0) (ht : 0 < t) (N : ℕ) (f : ScalarL2 W) :
    ‖(extendedStep W hU.measurableSet hUD ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1)) f -
      extendedHeat W hd hU hUD hb hc hn t f‖ ≤ Spectral.eulerError N * ‖f‖ := by
  rw [extendedStep, L2Restriction.compressed_pow_positive]
  let m := W.measure_restrictDomain hUD hU.measurableSet
  change ‖L2Restriction.extendL hU.measurableSet m
      ((neumannStep (W.restrictDomain hUD) ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1))
        (L2Restriction.restrict m f)) -
    L2Restriction.extendL hU.measurableSet m
      (neumannHeat (W.restrictDomain hUD) hd hU hb hc hn t (L2Restriction.restrict m f))‖ ≤ _
  rw [← map_sub, L2Restriction.extendL_apply, L2Restriction.extend_norm]
  have he := neumannHeat_uniform_euler (W.restrictDomain hUD) hd hU hb hc hn t ht N
    (L2Restriction.restrict m f)
  rw [FunLike.coe_pow_eq_iterate]
  exact he.trans (mul_le_mul_of_nonneg_left (L2Restriction.restrict_norm_le m f) (Spectral.eulerError_nonneg N))

end HotSpots.InnerDomain
