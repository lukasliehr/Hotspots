import HotSpots.Core.SpectralGap.CoreParityVariance
import HotSpots.Core.SpectralGap.CylinderParityGapSpectrum

/-! The actual core mixed value is the simple first positive full eigenvalue under the proved strict gap. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace HotSpots.CoreParity

open Cylinder WeightedSobolev

variable {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)

def firstValue {n : ℕ} (hn : 0 < n) : ℝ :=
  Variational.formValue (scalarMap (probability hD hψ hb β hn))
    (convexSpectrum (probability hD hψ hb β hn) (Nat.succ_pos n) (slab_open isOpen_ball)
      (slab_bounded isBounded_ball) (slab_convex (convex_ball _ _))
      (slab_nonempty (by norm_num : (-4 : ℝ) < 4) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))) 1

theorem firstValue_pos {n : ℕ} (hn : 0 < n) : 0 < firstValue hD hψ hb β hn :=
  convexSpectrum_first_positive (probability hD hψ hb β hn) (Nat.succ_pos n) (slab_open isOpen_ball)
    (slab_bounded isBounded_ball) (slab_convex (convex_ball _ _))
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))

theorem probability_symmetry {n : ℕ} (hn : 0 < n) :
    (fun z => (probability hD hψ hb β hn).density (reflection n z)) =ᵐ[
      volume.restrict (CorePotential.core n)] (probability hD hψ hb β hn).density :=
  normalizedWeight_symmetry (fullWeight hD hψ hb β n) (fullWeight_symmetry hD hψ hb β n)
    (full_volume_ne_zero hn)

theorem odd_ground_exists {n : ℕ} (hn : 0 < n) :
    ∃ u : graph (probability hD hψ hb β hn),
      IsFormEigenfunction (probability hD hψ hb β hn) (CoreMixed.coreValue hD.le hψ hb β n) u ∧
      weightedGraphReflection (probability hD hψ hb β hn) (probability_symmetry hD hψ hb β hn) u = -u ∧
      (∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
        0 < scalarMap (probability hD hψ hb β hn) u z) ∧
      (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
        scalarMap (probability hD hψ hb β hn) u z < 0) := by
  obtain ⟨u, he, ho, hp, hn'⟩ := normalized_odd_ground_exists IntervalBaseline.length_pos
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    (fullWeight hD hψ hb β n) (fullWeight_symmetry hD hψ hb β n)
    (full_volume_ne_zero hn) (half_volume_ne_zero hn)
  refine ⟨u, ?_, ho, hp, hn'⟩
  exact (congrArg (fun r : ℝ => IsFormEigenfunction (probability hD hψ hb β hn) r u)
    (half_mixedValue hD hψ hb β hn)).mp he

variable (hψsmooth : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)

include hcompact

omit hψ in
theorem firstValue_eq_core {n : ℕ} (hn : 0 < n) (htwo : 2 ≤ n)
    (hd : 0 < CoreMarginal.denominator (varianceScale ψ β b) n)
    (hg : 0 < gap D (varianceScale ψ β b) n)
    (hsep : CoreMixed.coreValue hD.le (hψsmooth.of_le (by simp)) hb β n < gap D (varianceScale ψ β b) n) :
    firstValue hD (hψsmooth.of_le (by simp)) hb β hn =
      CoreMixed.coreValue hD.le (hψsmooth.of_le (by simp)) hb β n := by
  have h := normalized_full_first_value_eq IntervalBaseline.length_pos
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    (fullWeight hD (hψsmooth.of_le (by simp)) hb β n)
    (fullWeight_symmetry hD (hψsmooth.of_le (by simp)) hb β n)
    (full_volume_ne_zero hn) (half_volume_ne_zero hn)
    (half_form_gap hD hψsmooth hcompact hb β hn htwo hd hg)
    ((half_mixedValue hD (hψsmooth.of_le (by simp)) hb β hn).trans_lt hsep)
  exact h.trans (half_mixedValue hD (hψsmooth.of_le (by simp)) hb β hn)

omit hψ in
theorem ground_finrank {n : ℕ} (hn : 0 < n) (htwo : 2 ≤ n)
    (hd : 0 < CoreMarginal.denominator (varianceScale ψ β b) n)
    (hg : 0 < gap D (varianceScale ψ β b) n)
    (hsep : CoreMixed.coreValue hD.le (hψsmooth.of_le (by simp)) hb β n < gap D (varianceScale ψ β b) n) :
    Module.finrank ℝ (Variational.formEigenspace (scalarMap (probability hD (hψsmooth.of_le (by simp)) hb β hn))
      (CoreMixed.coreValue hD.le (hψsmooth.of_le (by simp)) hb β n)) = 1 := by
  have h := normalized_ground_finrank IntervalBaseline.length_pos
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    (fullWeight hD (hψsmooth.of_le (by simp)) hb β n)
    (fullWeight_symmetry hD (hψsmooth.of_le (by simp)) hb β n)
    (full_volume_ne_zero hn) (half_volume_ne_zero hn)
    (half_form_gap hD hψsmooth hcompact hb β hn htwo hd hg)
    ((half_mixedValue hD (hψsmooth.of_le (by simp)) hb β hn).trans_lt hsep)
  exact (congrArg (fun r : ℝ => Module.finrank ℝ (Variational.formEigenspace
    (scalarMap (probability hD (hψsmooth.of_le (by simp)) hb β hn)) r))
      (half_mixedValue hD (hψsmooth.of_le (by simp)) hb β hn)).symm.trans h

end HotSpots.CoreParity
