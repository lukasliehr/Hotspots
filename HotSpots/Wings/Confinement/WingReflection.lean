import HotSpots.Wings.Confinement.WingDensity
import HotSpots.Sobolev.Cylinder.WeightedOrthogonal
import HotSpots.Sobolev.Cylinder.WeightTransport
import HotSpots.Sobolev.Cylinder.InvolutivePullback

/-! Actual reflection of the full wing graph and its weak eigenfunctions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Wing

open Cylinder WeightedSobolev

theorem reflection_domain (n : ℕ) (m : ℝ) : reflection n ⁻¹' Wing.domain n m = Wing.domain n m := by
  unfold Wing.domain
  rw [reflection_slab]
  congr 1 <;> ring

theorem domain_reflection_preserving (n : ℕ) (m : ℝ) :
    MeasurePreserving (reflection n) (volume.restrict (Wing.domain n m))
      (volume.restrict (Wing.domain n m)) := by
  simpa only [reflection_domain] using Orthogonal.preserving (reflection n) (Wing.domain n m)

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (reflection n z) = E z) (ell : ℝ)

include he in
theorem weight_reflection_preserving :
    MeasurePreserving (reflection n) (weight hc hm hM hn hE ell).measure (weight hc hm hM hn hE ell).measure := by
  apply BoundedWeight.preserving_of_density _ _ (reflection n).toHomeomorph.measurableEmbedding
    (domain_reflection_preserving n m)
  filter_upwards [weight_density hc hm hM hn hE ell,
    (domain_reflection_preserving n m).quasiMeasurePreserving.ae_eq (weight_density hc hm hM hn hE ell)]
    with z hz hr
  apply NNReal.coe_injective
  change ((weight hc hm hM hn hE ell).density z : ℝ) =
    ((weight hc hm hM hn hE ell).density (reflection n z) : ℝ)
  change ((weight hc hm hM hn hE ell).density (reflection n z) : ℝ) =
    density E c m ell (reflection n z) at hr
  rw [hz, hr]
  change Real.exp (-potential E c m ell z) = Real.exp (-potential E c m ell (reflection n z))
  rw [potential_even he]

def reflectGraph : graph (weight hc hm hM hn hE ell) →ₗᵢ[ℝ] graph (weight hc hm hM hn hE ell) :=
  WeightedSobolev.orthogonal (reflection n) _ _ (reflection_domain n m)
    (weight_reflection_preserving hc hm hM hn hE he ell)

theorem reflectGraph_scalar (F : graph (weight hc hm hM hn hE ell)) :
    scalarMap (weight hc hm hM hn hE ell) (reflectGraph hc hm hM hn hE he ell F)
      =ᵐ[(weight hc hm hM hn hE ell).measure] (fun z => scalarMap (weight hc hm hM hn hE ell) F (reflection n z)) :=
  WeightedSobolev.orthogonal_scalar (reflection n) _ _ (reflection_domain n m)
    (weight_reflection_preserving hc hm hM hn hE he ell) F

theorem reflectGraph_energy (F G : graph (weight hc hm hM hn hE ell)) :
    energy (weight hc hm hM hn hE ell) (reflectGraph hc hm hM hn hE he ell F)
      (reflectGraph hc hm hM hn hE he ell G) = energy (weight hc hm hM hn hE ell) F G :=
  WeightedSobolev.orthogonal_energy (reflection n) _ _ (reflection_domain n m)
    (weight_reflection_preserving hc hm hM hn hE he ell) F G

theorem reflectGraph_scalar_inner (F G : graph (weight hc hm hM hn hE ell)) :
    inner ℝ (scalarMap (weight hc hm hM hn hE ell) (reflectGraph hc hm hM hn hE he ell F))
      (scalarMap (weight hc hm hM hn hE ell) (reflectGraph hc hm hM hn hE he ell G)) =
      inner ℝ (scalarMap (weight hc hm hM hn hE ell) F) (scalarMap (weight hc hm hM hn hE ell) G) :=
  WeightedSobolev.orthogonal_scalar_inner (reflection n) _ _ (reflection_domain n m)
    (weight_reflection_preserving hc hm hM hn hE he ell) F G

theorem reflectGraph_involutive (F : graph (weight hc hm hM hn hE ell)) :
    reflectGraph hc hm hM hn hE he ell (reflectGraph hc hm hM hn hE he ell F) = F := by
  apply WeightedSobolev.scalarMap_injective _ (Wing.domain_open n m)
  apply Lp.ext
  exact InvolutivePullback.twice_ae (weight_reflection_preserving hc hm hM hn hE he ell)
    (reflection_involutive n) id (fun _ => rfl) (reflectGraph_scalar hc hm hM hn hE he ell F)
    (reflectGraph_scalar hc hm hM hn hE he ell (reflectGraph hc hm hM hn hE he ell F))

theorem reflectGraph_eigen {lam : ℝ} {F : graph (weight hc hm hM hn hE ell)}
    (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) lam F) :
    IsFormEigenfunction (weight hc hm hM hn hE ell) lam (reflectGraph hc hm hM hn hE he ell F) := by
  let W := weight hc hm hM hn hE ell
  let R := reflectGraph hc hm hM hn hE he ell
  have hinv := reflectGraph_involutive hc hm hM hn hE he ell
  refine ⟨?_, ?_⟩
  · intro hz
    have h := reflectGraph_scalar_inner hc hm hM hn hE he ell F F
    rw [hz, inner_zero_left, real_inner_self_eq_norm_sq] at h
    exact hF.1 (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))
  · intro v
    rw [variational_energy]
    calc
      energy W (R F) v = energy W (R F) (R (R v)) := by rw [hinv]
      _ = energy W F (R v) := reflectGraph_energy hc hm hM hn hE he ell F (R v)
      _ = lam * inner ℝ (scalarMap W F) (scalarMap W (R v)) :=
        (variational_energy W F (R v)).symm.trans (hF.2 (R v))
      _ = lam * inner ℝ (scalarMap W (R F)) (scalarMap W v) := by
        have hi := reflectGraph_scalar_inner hc hm hM hn hE he ell F (R v)
        rw [hinv] at hi
        exact congrArg (fun t : ℝ => lam * t) hi.symm

end HotSpots.Wing
