import HotSpots.Regularity.BoundaryH2.InteriorLocalizedIdentity
import HotSpots.Regularity.BoundaryH2.InteriorTestNorm
import HotSpots.Regularity.BoundaryH2.InteriorVectorDifferenceBound

/-! The energy inequality with every term bounded from the original data.
All quotient norms on the right are replaced by actual H1 bounds. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorEnergy
open Rectangles WeakDifference L2Raw BoundaryEnergy
variable {n : ℕ} {s R h κ C₀ C₁ B : ℝ}

theorem energy_inequality (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (hηb : ∀ x, |η x| ≤ 1) (hB : 0 ≤ B) (hBη : ∀ x, ‖gradient η x‖ ≤ B)
    (a : Fin (n + 1))
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    (hA : ContDiffOn ℝ 1 A (interiorBox n R)) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hA₀ : ∀ x ∈ interiorBox n R, ‖A x‖ ≤ C₀) (hA₁ : ∀ x ∈ interiorBox n R, ‖fderiv ℝ A x‖ ≤ C₁)
    (hκ : ∀ x ∈ interiorBox n R, ∀ z : Space (n + 1), κ * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    {u f : Space (n + 1) → ℝ} {Du G : Space (n + 1) → Space (n + 1)}
    {DG : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u Du) (hf : MemLp f 2 (volume.restrict (interiorBox n R)))
    (hG : MemLp G 2 (volume.restrict (interiorBox n R)))
    (hDG : ∀ i, HasH1Gradient (interiorBox n R) (fun x => inner ℝ (EuclideanSpace.single i 1) (G x)) (DG i))
    (heq : InteriorPDE.WeakEquation R A Du f G) :
    let X := size (volume.restrict (interiorBox n s)) (principal η (EuclideanSpace.single a 1) h Du)
    let U := size (volume.restrict (interiorBox n R)) Du
    let F := size (volume.restrict (interiorBox n R)) f
    let H := ∑ i, size (volume.restrict (interiorBox n R)) (DG i)
    κ * X ^ 2 ≤ (F + H) * (X + 2 * B * U) + C₀ * X * (2 * B * U) +
      (C₁ * U) * X + (C₁ * U) * (2 * B * U) := by
  dsimp only
  let v := EuclideanSpace.single a (1 : ℝ)
  let μ := volume.restrict (interiorBox n s)
  let ν := volume.restrict (interiorBox n R)
  let τ := volume.restrict (wholeSpace n)
  let P := principal η v h Du
  let E := edge η v h u
  let Q := commutator η v h A Du
  let V := testGradient η v h u Du
  have hR : 0 < R := by linarith [abs_nonneg h]
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR) (fun _ => hsR)
  have hshift := interiorBox_shift hs hsmall a
  have hq := raw_memLp_on v h hsub hshift hu.1
  have hz := raw_memLp_on v h hsub hshift hu.2.1
  have hp : MemLp P 2 μ := principal_memLp η v h hz
  have he : MemLp E 2 μ := edge_memLp η v h hq
  have hc : MemLp Q 2 μ := commutator_memLp hs hsmall η hA hC₁ hA₁ a hu.2.1
  have hv : MemLp V 2 μ := testGradient_memLp η v h hq hz
  have hAd : AEStronglyMeasurable (fun x => A (x + h • v)) μ :=
    (hA.continuousOn.comp (continuous_id.add continuous_const).continuousOn hshift).aestronglyMeasurable
      (interiorBox_open n s).measurableSet
  have hAb : ∀ᵐ x ∂μ, ‖A (x + h • v)‖ ≤ C₀ := by
    filter_upwards [ae_restrict_mem (interiorBox_open n s).measurableSet] with x hx
    exact hA₀ _ (hshift hx)
  have hAe : ∀ᵐ x ∂μ, ∀ z : Space (n + 1), κ * ‖z‖ ^ 2 ≤ inner ℝ (A (x + h • v) z) z := by
    filter_upwards [ae_restrict_mem (interiorBox_open n s).measurableSet] with x hx
    exact hκ _ (hshift hx)
  have hflux := operator_memLp (hA.continuousOn.aestronglyMeasurable (interiorBox_open n R).measurableSet) hu.2.1
    (show ∀ᵐ x ∂ν, ‖A x‖ ≤ C₀ from by
      filter_upwards [ae_restrict_mem (interiorBox_open n R).measurableSet] with x hx
      exact hA₀ x hx)
  have hid := InteriorPDE.localized_identity hs hsmall η hη a hu hflux hG heq
  have hlow := integral_energy_lower hAd hp hc he hC₀ hAb hAe
  have hEn : size μ E ≤ 2 * B * size ν Du :=
    (edge_size_le η v h hq hB hBη).trans
      (mul_le_mul_of_nonneg_left (fullBox_raw_size_le hs hsmall hh hu a) (by positivity))
  have hQn : size μ Q ≤ C₁ * size ν Du := commutator_size_le hs hsmall η hηb hA hC₁ hA₁ a hu.2.1
  have hVn : size μ V ≤ size μ P + 2 * B * size ν Du := by
    have ht := testGradient_size_le η v h hq hz hηb
    change size μ V ≤ size μ P + size μ E at ht
    linarith
  have htest := InteriorDifference.value_weak hs hsmall η hη a hu
  have hrawtest := InvariantDifference.raw_memLp v (wholeSpace_shift a) (-h) htest.1
  have hfs := BoundaryPDE.indicator_memLp (H := wholeSpace n) (interiorBox_open n R).measurableSet hf
  have hIf := integral_mul_le hfs hrawtest
  rw [indicator_size (interiorBox_open n R).measurableSet (interiorBox_subset_wholeSpace hR) hf] at hIf
  have hIfb := hIf.trans (mul_le_mul_of_nonneg_left
    (test_size_le hs hsmall hh η hη hηb a hu hB hBη) (size_nonneg f))
  have hrawG := raw_memLp_on v h hsub hshift hG
  have hIG := integral_inner_le hrawG hv
  have hIGb := hIG.trans (mul_le_mul (interior_vector_raw_size_le hs hsmall hh hG hDG a) hVn
    (size_nonneg V) (Finset.sum_nonneg fun i _ => size_nonneg (DG i)))
  change κ * size μ P ^ 2 ≤ _
  change (∫ x, inner ℝ (A (x + h • v) (P x) + Q x) (P x + E x) ∂μ) = _ at hid
  rw [hid] at hlow
  have hPn := size_nonneg (μ := μ) P
  have hUn := size_nonneg (μ := ν) Du
  have hEn₀ := size_nonneg (μ := μ) E
  have hQn₀ := size_nonneg (μ := μ) Q
  have hcross₁ : C₀ * size μ P * size μ E ≤ C₀ * size μ P * (2 * B * size ν Du) := by gcongr
  have hcross₂ : size μ Q * size μ P ≤ (C₁ * size ν Du) * size μ P := by gcongr
  have hcross₃ : size μ Q * size μ E ≤ (C₁ * size ν Du) * (2 * B * size ν Du) := by gcongr
  have hneg := neg_le_abs (∫ x in wholeSpace n, (interiorBox n R).indicator f x *
    raw v (-h) (InteriorDifference.value s η a h u) x)
  have hpos := le_abs_self (∫ x in interiorBox n s, inner ℝ (raw v h G x) (V x))
  nlinarith only [hlow, hIfb, hIGb, hcross₁, hcross₂, hcross₃, hneg, hpos]

end HotSpots.InteriorEnergy
