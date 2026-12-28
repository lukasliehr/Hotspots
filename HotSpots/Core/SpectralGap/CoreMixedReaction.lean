import HotSpots.Core.SpectralGap.CoreMixedTest

/-! Measurability and integrability of the actual reaction term in the mixed flux comparison. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.CoreMixed

open Cylinder WeightedSobolev

def reaction {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ) (a : Space n → ℝ)
    (z : Space (n + 1)) : ℝ :=
  baseline hA ε * profile hA ε (axial n z) +
    (a (coordinate n z).2 - 2) * slope hA ε (axial n z)

theorem coefficient_memLp {n : ℕ} {A b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : Weight (domain A B))
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict B))
    (ha : ∀ y ∈ B, a y ∈ Icc 2 b) :
    MemLp (fun z : Space (n + 1) => a (coordinate n z).2 - 2) ∞ W.measure := by
  let : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  have htail : Measure.QuasiMeasurePreserving (fun z : Space (n + 1) => (coordinate n z).2)
      (volume.restrict (domain A B)) (volume.restrict B) :=
    Measure.quasiMeasurePreserving_snd.comp (coordinate_restrict A B).quasiMeasurePreserving
  apply W.memLp_iff.mpr
  apply MemLp.of_bound ((hm.comp_quasiMeasurePreserving htail).sub_const 2).aestronglyMeasurable (b - 2)
  filter_upwards [ae_restrict_mem (domain_open ho).measurableSet] with z hz
  have h := ha _ hz.2
  change ‖a (coordinate n z).2 - 2‖ ≤ b - 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2]

theorem reaction_memLp {n : ℕ} {A b : ℝ} {B : Set (Space n)} (hA : 0 < A)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : Weight (domain A B)) (ε : ℝ)
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict B))
    (ha : ∀ y ∈ B, a y ∈ Icc 2 b) : MemLp (reaction hA ε a) 2 W.measure := by
  have hf : MemLp (axialLift n (profile hA ε)) 2 W.measure :=
    W.memLp_iff.mpr (axialLift_memLp ho hb (profile_smooth hA ε).continuousOn)
  have hg : MemLp (axialLift n (slope hA ε)) 2 W.measure :=
    W.memLp_iff.mpr (axialLift_memLp ho hb (slope_smooth hA ε).continuousOn)
  exact (hf.const_mul (baseline hA ε)).add (hg.mul' (coefficient_memLp ho hb W hm ha))

theorem reaction_mul_integrable {n : ℕ} {A b : ℝ} {B : Set (Space n)} (hA : 0 < A)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : Weight (domain A B)) (ε : ℝ)
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict B))
    (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (u : graph W) :
    Integrable (fun z => reaction hA ε a z * scalarMap W u z) W.measure :=
  (reaction_memLp hA ho hb W ε hm ha).integrable_mul (Lp.memLp (scalarMap W u))

end HotSpots.CoreMixed
