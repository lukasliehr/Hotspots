import HotSpots.Core.SpectralGap.CylinderMixedWeightChange
import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Positive rescaling and actual probability normalization preserve every mixed eigenvalue. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem mixedValue_eq_of_density_mul (w v : Weight (domain A B)) {c : ℝ} (hcpos : 0 < c)
    (he : (fun z => (v.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
      (fun z => c * (w.density z : ℝ))) (i : ℕ) :
    mixedValue hA ho hb hc hn v i = mixedValue hA ho hb hc hn w i := by
  have h := mixed_weight_compare hA ho hb hc hn w v hcpos hcpos
    (he.mono fun _ hz => hz.symm.le) (he.mono fun _ hz => hz.le) i
  have hh : mixedValue hA ho hb hc hn w i ≤ mixedValue hA ho hb hc hn v i ∧
      mixedValue hA ho hb hc hn v i ≤ mixedValue hA ho hb hc hn w i := by
    simpa only [div_self hcpos.ne', one_mul] using h
  exact le_antisymm hh.2 hh.1

theorem mixedValue_scale (w : Weight (domain A B)) (c : ℝ≥0) (hcpos : 0 < c) (i : ℕ) :
    mixedValue hA ho hb hc hn (w.scale c hcpos) i = mixedValue hA ho hb hc hn w i := by
  apply mixedValue_eq_of_density_mul hA ho hb hc hn w (w.scale c hcpos)
    (c := (c : ℝ)) (by exact_mod_cast hcpos) (i := i)
  exact Eventually.of_forall fun _ => rfl

theorem mixedValue_normalize (w : Weight (domain A B))
    [IsFiniteMeasure (volume.restrict (domain A B))] (hμ : volume.restrict (domain A B) ≠ 0) (i : ℕ) :
    mixedValue hA ho hb hc hn (w.normalize hμ) i = mixedValue hA ho hb hc hn w i := by
  unfold BoundedWeight.normalize
  exact mixedValue_scale hA ho hb hc hn w _ _ i

end HotSpots.Cylinder
