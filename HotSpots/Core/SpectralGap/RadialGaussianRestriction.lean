import HotSpots.Core.SpectralGap.RadialGaussianTruncation
import HotSpots.Core.SpectralGap.IntervalACWeakPair

/-! The restriction of the actual radial law is a bounded positive weight
on every positive truncated interval. Full weighted L2 data therefore give
ordinary local weak pairs, without assuming any behavior at zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.RadialGaussian

def restrictionWeight (n : ℕ) {ε R : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R) :
    BoundedWeight (volume.restrict (Ioo ε R)) :=
  ContinuousInterval.weight hεR (normalizedDensity n R) (normalizedDensity_continuous n R).continuousOn
    (fun x hx => mul_pos (inv_pos.mpr (mass_pos n hR)) (density_pos n (r := x) (hε.trans_le hx.1)))

theorem restrictionWeight_measure (n : ℕ) {ε R : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R) :
    (restrictionWeight n hR hε hεR).measure = (probability n hR).restrict (Ioo ε R) := by
  have he : Ioo ε R ∩ Ioo 0 R = Ioo ε R :=
    inter_eq_left.mpr (fun _ hx => ⟨hε.trans hx.1, hx.2⟩)
  rw [probability, restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, he]
  rfl

theorem memLp_restrict_positive {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) {ε R : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R)
    {F : ℝ → E} {p : ℝ≥0∞} (hF : MemLp F p (probability n hR)) :
    MemLp F p (volume.restrict (Ioo ε R)) := by
  apply (restrictionWeight n hR hε hεR).memLp_iff.mp
  rw [restrictionWeight_measure]
  exact hF.mono_measure Measure.restrict_le_self

theorem probability_integrable_density (n : ℕ) {R : ℝ} (hR : 0 < R)
    {F : ℝ → ℝ} (hF : Integrable F (probability n hR)) :
    Integrable (fun x => density n x * F x) (volume.restrict (Ioo 0 R)) := by
  have hm := (normalizedDensity_integrable n R).aestronglyMeasurable.aemeasurable.real_toNNReal
  have hi : Integrable (fun x => (Real.toNNReal (normalizedDensity n R x) : ℝ) * F x)
      (volume.restrict (Ioo 0 R)) :=
    (integrable_withDensity_iff_integrable_coe_smul₀ hm).mp hF
  have hi' : Integrable (fun x => normalizedDensity n R x * F x) (volume.restrict (Ioo 0 R)) := by
    apply hi.congr
    filter_upwards [normalizedDensity_nonneg n hR] with x hx
    rw [Real.coe_toNNReal _ hx]
  apply (hi'.const_mul (mass n R)).congr
  filter_upwards [] with x
  change mass n R * (normalizedDensity n R x * F x) = density n x * F x
  unfold normalizedDensity
  field_simp [(mass_pos n hR).ne']

theorem ac_weakPair_on_positive_interval (n : ℕ) {ε R : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R)
    {f : ℝ → ℝ} (hfac : AbsolutelyContinuousOnInterval f ε R)
    (hf : MemLp f 2 (probability n hR)) (hg : MemLp (deriv f) 2 (probability n hR)) :
    RealLine.HasWeakDerivative (Ioo ε R) f (deriv f) :=
  RealLine.weakDerivative_of_ac_deriv_interval hεR.le hfac
    (memLp_restrict_positive n hR hε hεR hf) (memLp_restrict_positive n hR hε hεR hg)

end HotSpots.RadialGaussian
