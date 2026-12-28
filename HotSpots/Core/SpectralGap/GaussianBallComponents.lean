import HotSpots.Core.SpectralGap.GaussianBallRadialAverage

/-! Orthogonal radial and tangential energy components in actual polar coordinates. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.SphereAnalysis

variable {n : ℕ}

theorem norm_decomposition (u : Polar.UnitSphere n) (v : Space n) :
    ‖v‖ ^ 2 = (inner ℝ (u : Space n) v) ^ 2 + ‖tangentProjection u v‖ ^ 2 := by
  have hh := norm_radial_add_tangent u (inner ℝ (u : Space n) v) v
  have he : inner ℝ (u : Space n) v • (u : Space n) + tangentProjection u v = v := by
    rw [tangentProjection_apply]
    abel
  rwa [he] at hh

theorem norm_tangentProjection_le (u : Polar.UnitSphere n) (v : Space n) : ‖tangentProjection u v‖ ≤ ‖v‖ := by
  have hh := norm_decomposition u v
  nlinarith [sq_nonneg (inner ℝ (u : Space n) v), norm_nonneg (tangentProjection u v), norm_nonneg v]

end HotSpots.SphereAnalysis

namespace HotSpots.GaussianBall

variable {n : ℕ} {f : Space n → ℝ} {L : ℝ≥0}

def radialComponent (f : Space n → ℝ) (z : Polar.UnitSphere n × ℝ) : ℝ :=
  inner ℝ (z.1 : Space n) (gradient f (point n z))

def tangentialComponent (f : Space n → ℝ) (z : Polar.UnitSphere n × ℝ) : Space n :=
  SphereAnalysis.tangentProjection z.1 (gradient f (point n z))

theorem components_energy (f : Space n → ℝ) (z : Polar.UnitSphere n × ℝ) :
    ‖gradient f (point n z)‖ ^ 2 = (radialComponent f z) ^ 2 + ‖tangentialComponent f z‖ ^ 2 :=
  SphereAnalysis.norm_decomposition z.1 (gradient f (point n z))

theorem radialComponent_continuous (hf : ContDiff ℝ 1 f) : Continuous (radialComponent f) :=
  (continuous_subtype_val.comp continuous_fst).inner ((continuous_gradient hf).comp (point_continuous n))

theorem tangentialComponent_continuous (hf : ContDiff ℝ 1 f) : Continuous (tangentialComponent f) := by
  have hu : Continuous (fun z : Polar.UnitSphere n × ℝ => (z.1 : Space n)) :=
    continuous_subtype_val.comp continuous_fst
  have hg := (continuous_gradient hf).comp (point_continuous n)
  change Continuous (fun z => gradient f (point n z) -
    inner ℝ (z.1 : Space n) (gradient f (point n z)) • (z.1 : Space n))
  have hi : Continuous (fun z : Polar.UnitSphere n × ℝ =>
      inner ℝ (z.1 : Space n) (gradient f (point n z))) := hu.inner hg
  exact hg.sub (hi.smul hu)

theorem radialComponent_bound (hL : LipschitzWith L f) (z : Polar.UnitSphere n × ℝ) :
    ‖radialComponent f z‖ ≤ (L : ℝ) := by
  apply (norm_inner_le_norm _ _).trans
  rw [SphereAnalysis.sphere_norm, one_mul]
  exact LipschitzAnalysis.norm_gradient_le hL _

theorem tangentialComponent_bound (hL : LipschitzWith L f) (z : Polar.UnitSphere n × ℝ) :
    ‖tangentialComponent f z‖ ≤ (L : ℝ) :=
  (SphereAnalysis.norm_tangentProjection_le _ _).trans (LipschitzAnalysis.norm_gradient_le hL _)

theorem radialComponent_memLp_two (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    MemLp (radialComponent f) 2 ((Polar.sphereProbability n).prod (RadialGaussian.probability n hR)) := by
  let : IsProbabilityMeasure (Polar.sphereProbability n) := Polar.sphereProbability_isProbability hn
  exact MemLp.of_bound (radialComponent_continuous hf).aestronglyMeasurable (L : ℝ)
    (Eventually.of_forall (radialComponent_bound hL))

theorem tangentialComponent_memLp_two (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    MemLp (tangentialComponent f) 2 ((Polar.sphereProbability n).prod (RadialGaussian.probability n hR)) := by
  let : IsProbabilityMeasure (Polar.sphereProbability n) := Polar.sphereProbability_isProbability hn
  exact MemLp.of_bound (tangentialComponent_continuous hf).aestronglyMeasurable (L : ℝ)
    (Eventually.of_forall (tangentialComponent_bound hL))

end HotSpots.GaussianBall
