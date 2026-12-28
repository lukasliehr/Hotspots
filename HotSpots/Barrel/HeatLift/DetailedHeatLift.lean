import HotSpots.Assembly.ExtremaLimits
import HotSpots.Barrel.HeatLift.TwoStageUniformLimit

/-! The complete abstract heat-lift deduction.  Its input is the comparison
estimate obtained from the mixed problem at each fixed positive heat shift.
The theorem first sends the barrel dimension to infinity, only then removes
the shift, and finally treats the full, outer and vertical signed maxima. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots

/-- The maximum of the pointwise absolute error on a set. -/
def uniformError {X : Type*} (S : Set X) (f g : X → ℝ) : ℝ :=
  sSup ((fun x => |f x - g x|) '' S)

theorem compact_uniformError_bounds {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty)
    {f g : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {ε : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ ε) :
    0 ≤ uniformError S f g ∧ uniformError S f g ≤ ε := by
  have hc : ContinuousOn (fun x => |f x - g x|) S := (hf.sub hg).abs
  obtain ⟨x, hx, hmax⟩ := (hS.image_of_continuousOn hc).sSup_mem
    (hne.image fun x => |f x - g x|)
  change 0 ≤ sSup ((fun x => |f x - g x|) '' S) ∧
    sSup ((fun x => |f x - g x|) '' S) ≤ ε
  rw [← hmax]
  exact ⟨abs_nonneg _, hfg x hx⟩

theorem le_compact_uniformError {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty)
    {f g : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {x : X} (hx : x ∈ S) :
    |f x - g x| ≤ uniformError S f g := by
  have hc : ContinuousOn (fun x => |f x - g x|) S := (hf.sub hg).abs
  exact ((hS.image_of_continuousOn hc).isLUB_sSup
    (hne.image fun x => |f x - g x|)).1
      (mem_image_of_mem (fun x => |f x - g x|) hx)

theorem uniformError_tendsto_zero_of_tendstoUniformlyOn
    {X : Type*} [TopologicalSpace X] [PseudoMetricSpace X]
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty)
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, ContinuousOn (f n) S) (hg : ContinuousOn g S)
    (hfg : TendstoUniformlyOn f g atTop S) :
    Tendsto (fun n => uniformError S (f n) g) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hfg (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  have hpoint := hN n hn
  have hbound : ∀ x ∈ S, |f n x - g x| ≤ ε / 2 := by
    intro x hx
    simpa only [Real.dist_eq, abs_sub_comm] using (hpoint x hx).le
  have hb := compact_uniformError_bounds hS hne (hf n) hg hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb.1]
  exact hb.2.trans_lt (half_lt_self hε)

theorem tendsto_of_abs_sub_le_error {a : ℕ → ℝ} {A : ℝ} {error : ℕ → ℝ}
    (herror : Tendsto error atTop (𝓝 0))
    (hbound : ∀ n, |a n - A| ≤ error n) :
    Tendsto a atTop (𝓝 A) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (herror.eventually (eventually_lt_nhds hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hbound n).trans_lt (hN n hn)

/-- Abstract data used by the detailed heat-lift deduction.  `regularized m n`
is the heat lift with a fixed positive regularization index `m`; `heatLift n`
is the unregularized lift on the `n`th barrel pullback.  The comparison
remainder may depend arbitrarily on `m`, but must vanish as `n → ∞` for every
fixed `m`.  No estimate uniform in `m` is assumed. -/
structure HeatLiftComparisonData
    (X O V : Type*) [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace V] where
  fullSet : Set X
  outerSet : Set O
  verticalSet : Set V
  full_compact : IsCompact fullSet
  outer_compact : IsCompact outerSet
  vertical_compact : IsCompact verticalSet
  full_nonempty : fullSet.Nonempty
  outer_nonempty : outerSet.Nonempty
  vertical_nonempty : verticalSet.Nonempty
  outerMap : O → X
  verticalMap : V → X
  outerMap_continuous : ContinuousOn outerMap outerSet
  verticalMap_continuous : ContinuousOn verticalMap verticalSet
  outerMap_maps : MapsTo outerMap outerSet fullSet
  verticalMap_maps : MapsTo verticalMap verticalSet fullSet
  actual : ℕ → X → ℝ
  regularized : ℕ → ℕ → X → ℝ
  heatLift : ℕ → X → ℝ
  limitLift : X → ℝ
  outerLimit : O → ℝ
  verticalLimit : V → ℝ
  actual_continuous : ∀ n, ContinuousOn (actual n) fullSet
  regularized_continuous : ∀ m n, ContinuousOn (regularized m n) fullSet
  heatLift_continuous : ∀ n, ContinuousOn (heatLift n) fullSet
  limitLift_continuous : ContinuousOn limitLift fullSet
  outerLimit_continuous : ContinuousOn outerLimit outerSet
  verticalLimit_continuous : ContinuousOn verticalLimit verticalSet
  outer_limit_identity : ∀ x ∈ outerSet, limitLift (outerMap x) = outerLimit x
  vertical_limit_identity : ∀ x ∈ verticalSet, limitLift (verticalMap x) = verticalLimit x
  shiftError : ℕ → ℝ
  comparisonRemainder : ℕ → ℕ → ℝ
  geometryError : ℕ → ℝ
  shift_nonnegative : ∀ m, 0 ≤ shiftError m
  remainder_nonnegative : ∀ m n, 0 ≤ comparisonRemainder m n
  geometry_nonnegative : ∀ n, 0 ≤ geometryError n
  shift_tendsto : Tendsto shiftError atTop (𝓝 0)
  remainder_tendsto : ∀ m, Tendsto (comparisonRemainder m) atTop (𝓝 0)
  geometry_tendsto : Tendsto geometryError atTop (𝓝 0)
  comparison_bound : ∀ m n x, x ∈ fullSet →
    |actual n x - regularized m n x| ≤ shiftError m + comparisonRemainder m n
  remove_shift_bound : ∀ m n x, x ∈ fullSet →
    |regularized m n x - heatLift n x| ≤ shiftError m
  pullback_time_bound : ∀ n x, x ∈ fullSet →
    |heatLift n x - limitLift x| ≤ geometryError n

namespace HeatLiftComparisonData

variable {X O V : Type*} [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace V]
    (A : HeatLiftComparisonData X O V)

def liftError (n : ℕ) : ℝ := uniformError A.fullSet (A.actual n) (A.heatLift n)

def totalError (n : ℕ) : ℝ := uniformError A.fullSet (A.actual n) A.limitLift

def fullMaximum (n : ℕ) : ℝ := sSup (A.actual n '' A.fullSet)

def fullLimitMaximum : ℝ := sSup (A.limitLift '' A.fullSet)

def outerMaximum (n : ℕ) : ℝ :=
  sSup ((fun x => A.actual n (A.outerMap x)) '' A.outerSet)

def outerLimitMaximum : ℝ := sSup (A.outerLimit '' A.outerSet)

def verticalMaximum (n : ℕ) : ℝ :=
  sSup ((fun x => A.actual n (A.verticalMap x)) '' A.verticalSet)

def verticalLimitMaximum : ℝ := sSup (A.verticalLimit '' A.verticalSet)

/-- By the exact outer/vertical decomposition of the barrel frontier, its
signed maximum is the maximum of the two component maxima. -/
def boundaryMaximum (n : ℕ) : ℝ := max (A.outerMaximum n) (A.verticalMaximum n)

def boundaryLimitMaximum : ℝ := max A.outerLimitMaximum A.verticalLimitMaximum

def ratio (n : ℕ) : ℝ := A.fullMaximum n / A.boundaryMaximum n

def limitRatio : ℝ := A.fullLimitMaximum / A.boundaryLimitMaximum

theorem comparison_pointwise (m n : ℕ) {x : X} (hx : x ∈ A.fullSet) :
    |A.actual n x - A.heatLift n x| ≤
      2 * A.shiftError m + A.comparisonRemainder m n := by
  calc
    |A.actual n x - A.heatLift n x| ≤
        |A.actual n x - A.regularized m n x| +
          |A.regularized m n x - A.heatLift n x| := by
            simpa only [sub_eq_add_neg] using
              abs_sub_le (A.actual n x) (A.regularized m n x) (A.heatLift n x)
    _ ≤ (A.shiftError m + A.comparisonRemainder m n) + A.shiftError m :=
      add_le_add (A.comparison_bound m n x hx) (A.remove_shift_bound m n x hx)
    _ = _ := by ring

theorem liftError_nonnegative (n : ℕ) : 0 ≤ A.liftError n :=
  (compact_uniformError_bounds A.full_compact A.full_nonempty
    (A.actual_continuous n) (A.heatLift_continuous n)
    (fun _ hx => A.comparison_pointwise 0 n hx)).1

theorem liftError_le (m n : ℕ) :
    A.liftError n ≤ 2 * A.shiftError m + A.comparisonRemainder m n :=
  (compact_uniformError_bounds A.full_compact A.full_nonempty
    (A.actual_continuous n) (A.heatLift_continuous n)
    (fun _ hx => A.comparison_pointwise m n hx)).2

/-- The regularized comparison proves the unregularized heat-lift error only
in the order `n → ∞` first and `m → ∞` second. -/
theorem liftError_tendsto : Tendsto A.liftError atTop (𝓝 0) :=
  tendsto_zero_of_two_stage A.liftError A.shiftError A.comparisonRemainder
    A.liftError_nonnegative A.shift_tendsto A.remainder_tendsto A.liftError_le

theorem total_pointwise (n : ℕ) {x : X} (hx : x ∈ A.fullSet) :
    |A.actual n x - A.limitLift x| ≤ A.liftError n + A.geometryError n := by
  calc
    |A.actual n x - A.limitLift x| ≤
        |A.actual n x - A.heatLift n x| + |A.heatLift n x - A.limitLift x| := by
          simpa only [sub_eq_add_neg] using
            abs_sub_le (A.actual n x) (A.heatLift n x) (A.limitLift x)
    _ ≤ A.liftError n + A.geometryError n := add_le_add
      (le_compact_uniformError A.full_compact A.full_nonempty
        (A.actual_continuous n) (A.heatLift_continuous n) hx)
      (A.pullback_time_bound n x hx)

theorem totalError_nonnegative (n : ℕ) : 0 ≤ A.totalError n :=
  (compact_uniformError_bounds A.full_compact A.full_nonempty
    (A.actual_continuous n) A.limitLift_continuous
    (fun _ hx => A.total_pointwise n hx)).1

theorem totalError_le (n : ℕ) :
    A.totalError n ≤ A.liftError n + A.geometryError n :=
  (compact_uniformError_bounds A.full_compact A.full_nonempty
    (A.actual_continuous n) A.limitLift_continuous
    (fun _ hx => A.total_pointwise n hx)).2

/-- Uniform convergence on the complete fixed pullback.  Surjectivity of the
actual radial pullback identifies this scalar with the supremum over the
entire varying barrel closure. -/
theorem totalError_tendsto : Tendsto A.totalError atTop (𝓝 0) := by
  have hupper : Tendsto (fun n => A.liftError n + A.geometryError n) atTop (𝓝 0) := by
    simpa only [zero_add] using A.liftError_tendsto.add A.geometry_tendsto
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (A.totalError_nonnegative n)
  · intro b hb
    filter_upwards [hupper.eventually (eventually_lt_nhds hb)] with n hn
    exact (A.totalError_le n).trans_lt hn

theorem fullMaximum_tendsto :
    Tendsto A.fullMaximum atTop (𝓝 A.fullLimitMaximum) := by
  apply tendsto_of_abs_sub_le_error A.totalError_tendsto
  intro n
  exact compact_maximum_stability A.full_compact A.full_nonempty
    (A.actual_continuous n) A.limitLift_continuous
    (fun x hx => le_compact_uniformError A.full_compact A.full_nonempty
      (A.actual_continuous n) A.limitLift_continuous hx)

theorem outerMaximum_error (n : ℕ) :
    |A.outerMaximum n - A.outerLimitMaximum| ≤ A.totalError n := by
  apply compact_maximum_stability A.outer_compact A.outer_nonempty
  · exact (A.actual_continuous n).comp A.outerMap_continuous A.outerMap_maps
  · exact A.outerLimit_continuous
  · intro x hx
    rw [← A.outer_limit_identity x hx]
    exact le_compact_uniformError A.full_compact A.full_nonempty
      (A.actual_continuous n) A.limitLift_continuous (A.outerMap_maps hx)

theorem outerMaximum_tendsto :
    Tendsto A.outerMaximum atTop (𝓝 A.outerLimitMaximum) :=
  tendsto_of_abs_sub_le_error A.totalError_tendsto A.outerMaximum_error

theorem verticalMaximum_error (n : ℕ) :
    |A.verticalMaximum n - A.verticalLimitMaximum| ≤ A.totalError n := by
  apply compact_maximum_stability A.vertical_compact A.vertical_nonempty
  · exact (A.actual_continuous n).comp A.verticalMap_continuous A.verticalMap_maps
  · exact A.verticalLimit_continuous
  · intro x hx
    rw [← A.vertical_limit_identity x hx]
    exact le_compact_uniformError A.full_compact A.full_nonempty
      (A.actual_continuous n) A.limitLift_continuous (A.verticalMap_maps hx)

theorem verticalMaximum_tendsto :
    Tendsto A.verticalMaximum atTop (𝓝 A.verticalLimitMaximum) :=
  tendsto_of_abs_sub_le_error A.totalError_tendsto A.verticalMaximum_error

theorem boundaryMaximum_tendsto :
    Tendsto A.boundaryMaximum atTop (𝓝 A.boundaryLimitMaximum) :=
  A.outerMaximum_tendsto.max A.verticalMaximum_tendsto

theorem boundaryLimitMaximum_pos
    (hpositive : ∃ x ∈ A.outerSet, 0 < A.outerLimit x) :
    0 < A.boundaryLimitMaximum := by
  obtain ⟨x, hx, hpos⟩ := hpositive
  have hout : A.outerLimit x ≤ A.outerLimitMaximum :=
    ((A.outer_compact.image_of_continuousOn A.outerLimit_continuous).isLUB_sSup
      (A.outer_nonempty.image A.outerLimit)).1 (mem_image_of_mem A.outerLimit hx)
  exact hpos.trans_le (hout.trans (le_max_left _ _))

/-- Detailed heat-lift conclusion: the entire lift converges uniformly, all
three fixed-pullback signed maxima converge, the two frontier pieces give the
boundary maximum, and positive normalization gives eventual denominator
positivity and convergence of the original quotient. -/
theorem detailed_heat_lift
    (hpositive : ∃ x ∈ A.outerSet, 0 < A.outerLimit x) :
    Tendsto A.liftError atTop (𝓝 0) ∧
      Tendsto A.totalError atTop (𝓝 0) ∧
      Tendsto A.fullMaximum atTop (𝓝 A.fullLimitMaximum) ∧
      Tendsto A.outerMaximum atTop (𝓝 A.outerLimitMaximum) ∧
      Tendsto A.verticalMaximum atTop (𝓝 A.verticalLimitMaximum) ∧
      Tendsto A.boundaryMaximum atTop (𝓝 A.boundaryLimitMaximum) ∧
      (∀ᶠ n in atTop, 0 < A.boundaryMaximum n) ∧
      Tendsto A.ratio atTop (𝓝 A.limitRatio) := by
  have hpos := A.boundaryLimitMaximum_pos hpositive
  obtain ⟨heventual, hratio, -⟩ := positive_denominator_quotient_limit
    A.fullMaximum_tendsto A.boundaryMaximum_tendsto hpos
  exact ⟨A.liftError_tendsto, A.totalError_tendsto, A.fullMaximum_tendsto,
    A.outerMaximum_tendsto, A.verticalMaximum_tendsto, A.boundaryMaximum_tendsto,
    heventual, hratio⟩

end HeatLiftComparisonData
end HotSpots
