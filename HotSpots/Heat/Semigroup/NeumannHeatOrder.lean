import HotSpots.Heat.Semigroup.FormEulerLimit
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum
import HotSpots.Heat.Semigroup.LpClosedOrder

/-! Positivity and order bounds for the actual weighted Neumann heat flow
on bounded nonempty open convex domains. Its spectrum is constructed from
the proved compact inclusion, and every Euler factor is an actual resolvent. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.WeightedSobolev

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (hd : 0 < d) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty)

def neumannHeat (t : ℝ≥0) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.heatOperator (scalarMap W) (convexSpectrum W hd ho hb hc hn)
    (scalarMap_norm_le_one W) t

theorem neumannHeat_zero : neumannHeat W hd ho hb hc hn 0 = ContinuousLinearMap.id ℝ _ :=
  Variational.heatOperator_zero _ _ _

theorem neumannHeat_euler_tendsto (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    Tendsto (fun n => Variational.eulerApprox (scalarMap W) (scalarMap_norm_le_one W) t ht n f)
      atTop (𝓝 (neumannHeat W hd ho hb hc hn t f)) :=
  Variational.eulerApprox_tendsto _ _ _ _ _ _

theorem neumannHeat_nonnegative (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, 0 ≤ neumannHeat W hd ho hb hc hn t f x := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [neumannHeat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.nonneg_of_tendsto (neumannHeat_euler_tendsto W hd ho hb hc hn t ht f)
    intro n
    exact OrderL2.ae_mem_iterate
      (neumannStep W ((t : ℝ) / (n + 1)) (div_pos ht (by positivity))) (Ici 0)
      (fun g hg => neumannStep_nonnegative W ho hb hc hn _ _ g hg) f hf (n + 1)

theorem neumannHeat_order (t : ℝ≥0) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, neumannHeat W hd ho hb hc hn t f x ≤ neumannHeat W hd ho hb hc hn t g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := neumannHeat_nonnegative W hd ho hb hc hn t (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout,
    Lp.coeFn_sub (neumannHeat W hd ho hb hc hn t g) (neumannHeat W hd ho hb hc hn t f)] with x hx hs
  rw [hs, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem neumannHeat_ae_norm_le (t : ℝ≥0) (f : ScalarL2 W) (B : ℝ)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ B) :
    ∀ᵐ x ∂W.measure, ‖neumannHeat W hd ho hb hc hn t f x‖ ≤ B := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [neumannHeat_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.norm_bound_of_tendsto (neumannHeat_euler_tendsto W hd ho hb hc hn t ht f) B
    intro n
    exact OrderL2.ae_mem_iterate
      (neumannStep W ((t : ℝ) / (n + 1)) (div_pos ht (by positivity))) {x | ‖x‖ ≤ B}
      (fun g hg => neumannStep_ae_norm_le W ho hb hc hn _ _ g B hg) f hf (n + 1)

theorem neumannHeat_eLpNorm_top_le (t : ℝ≥0) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) :
    eLpNorm (neumannHeat W hd ho hb hc hn t f) (⊤ : ENNReal) W.measure ≤
      eLpNorm f (⊤ : ENNReal) W.measure := by
  have hfin : eLpNormEssSup f W.measure ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hf.2.ne
  have hbound : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ (eLpNormEssSup f W.measure).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑f)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  have hout := neumannHeat_ae_norm_le W hd ho hb hc hn t f _ hbound
  simpa only [eLpNorm_exponent_top, ENNReal.ofReal_toReal hfin] using
    eLpNormEssSup_le_of_ae_bound hout

theorem neumannHeat_memLp_top (t : ℝ≥0) (f : ScalarL2 W)
    (hf : MemLp f (⊤ : ENNReal) W.measure) :
    MemLp (neumannHeat W hd ho hb hc hn t f) (⊤ : ENNReal) W.measure :=
  ⟨Lp.aestronglyMeasurable _, (neumannHeat_eLpNorm_top_le W hd ho hb hc hn t f hf).trans_lt hf.2⟩

theorem neumannHeat_one [IsFiniteMeasure (volume.restrict K)] (t : ℝ≥0) :
    neumannHeat W hd ho hb hc hn t (FiniteMean.oneL2 W.measure) = FiniteMean.oneL2 W.measure := by
  have h := Variational.heatOperator_eigenvector (scalarMap W) (convexSpectrum W hd ho hb hc hn)
    (scalarMap_norm_le_one W) t (constantOne_eigenfunction W ho hn)
  simpa only [neumannHeat, constantOne_scalar, Spectral.heatFactor, neg_zero, zero_mul,
    Real.exp_zero, one_smul] using h

theorem neumannHeat_constant [IsFiniteMeasure (volume.restrict K)] (t : ℝ≥0) (c : ℝ) :
    neumannHeat W hd ho hb hc hn t (c • FiniteMean.oneL2 W.measure) = c • FiniteMean.oneL2 W.measure := by
  rw [map_smul, neumannHeat_one]

theorem neumannHeat_unit_interval (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, f x ∈ Icc 0 1) :
    ∀ᵐ x ∂W.measure, neumannHeat W hd ho hb hc hn t f x ∈ Icc 0 1 := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hupper : ∀ᵐ x ∂W.measure, f x ≤ FiniteMean.oneL2 W.measure x := by
    filter_upwards [hf, FiniteMean.oneL2_ae W.measure] with x hx h1
    rw [h1]
    exact hx.2
  have hu := neumannHeat_order W hd ho hb hc hn t f _ hupper
  rw [neumannHeat_one] at hu
  filter_upwards [neumannHeat_nonnegative W hd ho hb hc hn t f (hf.mono fun _ hx => hx.1),
    hu, FiniteMean.oneL2_ae W.measure] with x hx hy h1
  exact ⟨hx, by rwa [h1] at hy⟩

end HotSpots.WeightedSobolev
