import HotSpots.Heat.Approximation.InnerDomainResolventLimit

/-! Instantiation for the actual restrictions of a fixed bounded positive
weight to arbitrary inner domains with eventual compact containment. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.InnerDomain
open WeightedSobolev

variable {d : ℕ} {D U : Set (Space d)} (W : Weight D)

def restrictedZeroStep (hU : MeasurableSet U) (hUD : U ⊆ D)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) : Ambient W :=
  zeroStep W (W.restrictDomain hUD) hU (W.measure_restrictDomain hUD hU) h hh f

theorem restrictedZeroStep_scalar_ae (hU : MeasurableSet U) (hUD : U ⊆ D)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    (restrictedZeroStep W hU hUD h hh f).fst =ᵐ[W.measure]
      U.indicator (scalarMap (W.restrictDomain hUD)
        (neumannStepLift (W.restrictDomain hUD) h hh
          (L2Restriction.restrict (W.measure_restrictDomain hUD hU) f))) :=
  L2Restriction.extend_ae hU (W.measure_restrictDomain hUD hU) _

theorem restrictedZeroStep_gradient_ae (hU : MeasurableSet U) (hUD : U ⊆ D)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    (restrictedZeroStep W hU hUD h hh f).snd =ᵐ[W.measure]
      U.indicator (gradientMap (W.restrictDomain hUD)
        (neumannStepLift (W.restrictDomain hUD) h hh
          (L2Restriction.restrict (W.measure_restrictDomain hUD hU) f))) :=
  L2Restriction.extend_ae hU (W.measure_restrictDomain hUD hU) _

theorem actual_inner_resolvent_convergence (hd : 0 < d) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    {A : ℕ → Set (Space d)} (hA : ∀ j, IsOpen (A j)) (hAD : ∀ j, A j ⊆ D)
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ A j)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    Tendsto (fun j =>
      ‖(restrictedZeroStep W (hA j).measurableSet (hAD j) h hh f).fst -
        scalarMap W (neumannStepLift W h hh f)‖ ^ 2 +
      h * ‖(restrictedZeroStep W (hA j).measurableSet (hAD j) h hh f).snd -
        gradientMap W (neumannStepLift W h hh f)‖ ^ 2)
      atTop (𝓝 0) :=
  inner_resolvent_energy_tendsto W (fun j => W.restrictDomain (hAD j))
    (fun j => (hA j).measurableSet) hAD
    (fun j => W.measure_restrictDomain (hAD j) (hA j).measurableSet) ho hinner h hh f hd hb hc hn

end HotSpots.InnerDomain
