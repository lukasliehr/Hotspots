import HotSpots.Heat.Semigroup.StepResolvent
import HotSpots.Heat.Semigroup.TruncationTests
import HotSpots.Spectrum.Forms.ConstantMode

/-! Positive-step resolvents on the actual full weighted Neumann graph:
negative-part testing proves positivity, hence order preservation.
The constructed constant zero mode proves preservation of constants. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

def neumannStepLift (W : Weight K) (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] graph W :=
  Variational.stepLift (scalarMap W) (scalarMap_norm_le_one W) s hs

def neumannStep (W : Weight K) (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.stepResolvent (scalarMap W) (scalarMap_norm_le_one W) s hs

theorem neumannStepLift_scalar (W : Weight K) (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) :
    scalarMap W (neumannStepLift W s hs f) = neumannStep W s hs f := rfl

theorem neumannStep_variational (W : Weight K) (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (v : graph W) :
    inner ℝ (scalarMap W (neumannStepLift W s hs f)) (scalarMap W v) +
      s * energy W (neumannStepLift W s hs f) v = inner ℝ f (scalarMap W v) := by
  have h := Variational.stepLift_variational (scalarMap W) (scalarMap_norm_le_one W) s hs f v
  rw [variational_energy] at h
  exact h

theorem neumannStep_unique (W : Weight K) (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (u : graph W)
    (hu : ∀ v, inner ℝ (scalarMap W u) (scalarMap W v) + s * energy W u v = inner ℝ f (scalarMap W v)) :
    u = neumannStepLift W s hs f := by
  apply Variational.stepLift_unique
  intro v
  rw [variational_energy]
  exact hu v

theorem neumannStep_norm_le (W : Weight K) (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) :
    ‖neumannStep W s hs f‖ ≤ ‖f‖ :=
  Variational.stepResolvent_norm_le (scalarMap W) (scalarMap_norm_le_one W) s hs f

theorem neumannStep_nonnegative (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) : ∀ᵐ x ∂W.measure, 0 ≤ neumannStep W s hs f x := by
  let u := neumannStepLift W s hs f
  let v := negativePart W ho hb hc hn u
  have he := neumannStep_variational W s hs f v
  change inner ℝ (scalarMap W u) (scalarMap W v) + s * energy W u v = inner ℝ f (scalarMap W v) at he
  have hi : inner ℝ (scalarMap W u) (scalarMap W v) = -‖scalarMap W v‖ ^ 2 :=
    negativePart_inner W ho hb hc hn u
  have hE : energy W u v = -energy W v v := negativePart_energy W ho hb hc hn u
  rw [hi, hE] at he
  have hrhs : 0 ≤ inner ℝ f (scalarMap W v) :=
    OrderL2.inner_nonneg f _ hf (negativePart_nonneg W ho hb hc hn u)
  have hzsq : ‖scalarMap W v‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖scalarMap W v‖, mul_nonneg hs.le (energy_nonneg W v)]
  have hz : scalarMap W v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzsq)
  exact nonneg_of_negativePart_zero W ho hb hc hn u hz

theorem neumannStep_order (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) (s : ℝ) (hs : 0 < s) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, neumannStep W s hs f x ≤ neumannStep W s hs g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := neumannStep_nonnegative W ho hb hc hn s hs (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (neumannStep W s hs g) (neumannStep W s hs f)] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem neumannStep_one (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
    (ho : IsOpen K) (hn : K.Nonempty) (s : ℝ) (hs : 0 < s) :
    neumannStep W s hs (FiniteMean.oneL2 W.measure) = FiniteMean.oneL2 W.measure := by
  have h := Variational.stepResolvent_eigenvector (scalarMap W) (scalarMap_norm_le_one W) s hs
    (constantOne_eigenfunction W ho hn)
  simpa only [neumannStep, constantOne_scalar, mul_zero, add_zero, inv_one, one_smul] using h

theorem neumannStep_constant (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
    (ho : IsOpen K) (hn : K.Nonempty) (s : ℝ) (hs : 0 < s) (c : ℝ) :
    neumannStep W s hs (c • FiniteMean.oneL2 W.measure) = c • FiniteMean.oneL2 W.measure := by
  rw [map_smul, neumannStep_one W ho hn s hs]

end HotSpots.WeightedSobolev
