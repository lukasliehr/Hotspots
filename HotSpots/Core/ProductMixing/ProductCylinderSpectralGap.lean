import HotSpots.Core.ProductMixing.ProductCylinderHeat
import HotSpots.Core.ProductMixing.GaussianBallSpectralGap
import HotSpots.Core.Interval.IntervalEigenvaluePerturbation
import HotSpots.Barrel.Angular.BarrelGraphDensity

/-! The actual ground eigenspace and the uniform next-mode gap for the
Gaussian product cylinder. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev

variable {n : ℕ} {A a ε : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (hnDim : 0 < n)
  (WB : Weight B) [IsProbabilityMeasure WB.measure]

theorem productEigenValue_ground :
    productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB (0, 0) =
      Interval.mixedValue hA (intervalWeight hA a ε) 0 := by
  unfold productEigenValue
  rw [WeightedSobolev.convexSpectrum_zero]
  ring

theorem productEigenValue_ge_ground (ij : ℕ × ℕ) :
    Interval.mixedValue hA (intervalWeight hA a ε) 0 ≤
      productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB ij := by
  have hi : Interval.mixedValue hA (intervalWeight hA a ε) 0 ≤
      Interval.mixedValue hA (intervalWeight hA a ε) ij.1 :=
    Variational.formValue_monotone _ _ (Nat.zero_le ij.1)
  have hj : 0 ≤ Variational.formValue (scalarMap WB)
      (transverseSpectrum ho hb hc hn hnDim WB) ij.2 :=
    Variational.formValue_nonneg _ _ (scalarMap_norm_le_one WB) ij.2
  unfold productEigenValue
  linarith

theorem productEigenValue_gap {γ : ℝ}
    (hgap : γ ≤ Interval.mixedValue hA (intervalWeight hA a ε) 1 -
      Interval.mixedValue hA (intervalWeight hA a ε) 0)
    (htrans : ∀ {j : ℕ}, 0 < j →
      2 ≤ Variational.formValue (scalarMap WB)
        (transverseSpectrum ho hb hc hn hnDim WB) j)
    {ij : ℕ × ℕ} (hij : ij ≠ (0, 0)) :
    Interval.mixedValue hA (intervalWeight hA a ε) 0 + min γ 2 ≤
      productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB ij := by
  rcases ij with ⟨i, j⟩
  by_cases hj : j = 0
  · subst j
    have hi0 : i ≠ 0 := by
      intro hi
      exact hij (Prod.ext hi rfl)
    have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
    have hmono : Interval.mixedValue hA (intervalWeight hA a ε) 1 ≤
        Interval.mixedValue hA (intervalWeight hA a ε) i :=
      Variational.formValue_monotone _ _ hi
    have hmin : min γ 2 ≤ γ := min_le_left _ _
    unfold productEigenValue
    rw [WeightedSobolev.convexSpectrum_zero, add_zero]
    linarith
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hmono : Interval.mixedValue hA (intervalWeight hA a ε) 0 ≤
        Interval.mixedValue hA (intervalWeight hA a ε) i :=
      Variational.formValue_monotone _ _ (Nat.zero_le i)
    have hbeta := htrans hjpos
    have hmin : min γ 2 ≤ 2 := min_le_right _ _
    unfold productEigenValue
    linarith

theorem product_eigen_coefficient_identity (hd : SmoothGraphDensity WB)
    {ν : ℝ}
    {u : Cylinder.mixedSpace hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB)}
    (hu : Variational.IsEigenfunction
      (Cylinder.mixedInclusion hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB)) ν u)
    (i j : ℕ) :
    (ν - productEigenValue (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB (i, j)) *
      inner ℝ
        (Cylinder.mixedInclusion hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB) u)
        (productEigenBasis (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB (i, j)) = 0 := by
  let J := Cylinder.mixedInclusion hA ho hb hc hn
    (productWeight (intervalWeight hA a ε) WB)
  let p := productFormVector (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd i j
  have h₁ := hu.2 p
  have hp := productFormVector_eigen (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd i j
  have h₂ := hp.2 u
  change Variational.energy J u p = ν * inner ℝ (J u) (J p) at h₁
  change Variational.energy J p u =
    productEigenValue (a := a) (ε := ε) hA ho hb hc hn hnDim WB (i, j) *
      inner ℝ (J p) (J u) at h₂
  rw [Variational.energy_comm J u p,
    productFormVector_scalar (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd i j] at h₁
  rw [productFormVector_scalar (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd i j,
    real_inner_comm] at h₂
  nlinarith

theorem product_eigenvalue_eq_mode (hd : SmoothGraphDensity WB)
    {ν : ℝ}
    {u : Cylinder.mixedSpace hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB)}
    (hu : Variational.IsEigenfunction
      (Cylinder.mixedInclusion hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB)) ν u) :
    ∃ ij : ℕ × ℕ,
      productEigenValue (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB ij = ν := by
  let J := Cylinder.mixedInclusion hA ho hb hc hn
    (productWeight (intervalWeight hA a ε) WB)
  let b := productEigenBasis (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB
  have hcoeff : ∃ ij : ℕ × ℕ, inner ℝ (J u) (b ij) ≠ 0 := by
    by_contra h
    push Not at h
    exact hu.1 (Variational.eq_zero_of_basis_inner b (J u) h)
  obtain ⟨⟨i, j⟩, hij⟩ := hcoeff
  refine ⟨(i, j), ?_⟩
  have hidentity := product_eigen_coefficient_identity (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd hu i j
  change (ν - productEigenValue (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB (i, j)) * inner ℝ (J u) (b (i, j)) = 0 at hidentity
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hidentity).resolve_right hij)).symm

theorem product_ground_eigenspace_of_gap (hd : SmoothGraphDensity WB)
    {γ : ℝ} (hγ : 0 < γ)
    (hmode : ∀ {ij : ℕ × ℕ}, ij ≠ (0, 0) →
      Interval.mixedValue hA (intervalWeight hA a ε) 0 + γ ≤
        productEigenValue (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB ij)
    {u : Cylinder.mixedSpace hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB)}
    (hu : Variational.IsEigenfunction
      (Cylinder.mixedInclusion hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB))
      (Interval.mixedValue hA (intervalWeight hA a ε) 0) u) :
    ∃ c : ℝ, u = c • productFormVector (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd 0 0 := by
  let J := Cylinder.mixedInclusion hA ho hb hc hn
    (productWeight (intervalWeight hA a ε) WB)
  let b := productEigenBasis (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB
  let c : ℝ := inner ℝ (J u) (b (0, 0))
  have hJu : J u = c • b (0, 0) := by
    apply Spectral.basis_ext b
    intro ij
    by_cases hij : ij = (0, 0)
    · subst ij
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        b.orthonormal.1, one_pow, mul_one]
    · rcases ij with ⟨i, j⟩
      have hstrict : Interval.mixedValue hA (intervalWeight hA a ε) 0 <
          productEigenValue (a := a) (ε := ε)
            hA ho hb hc hn hnDim WB (i, j) :=
        lt_of_lt_of_le (lt_add_of_pos_right _ hγ) (hmode hij)
      have hidentity := product_eigen_coefficient_identity (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB hd hu i j
      have hz : inner ℝ (J u) (b (i, j)) = 0 :=
        (mul_eq_zero.mp hidentity).resolve_left (sub_ne_zero.mpr hstrict.ne)
      rw [hz, inner_smul_left]
      have horth := b.orthonormal.inner_eq_zero (Ne.symm hij)
      rw [horth, mul_zero]
  refine ⟨c, Cylinder.mixed_inclusion_injective hA ho hb hc hn
    (productWeight (intervalWeight hA a ε) WB) ?_⟩
  rw [map_smul, productFormVector_scalar (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd 0 0]
  exact hJu

theorem mixed_ground_next_gap_of_modes (hd : SmoothGraphDensity WB)
    {γ : ℝ} (hγ : 0 < γ)
    (hmode : ∀ {ij : ℕ × ℕ}, ij ≠ (0, 0) →
      Interval.mixedValue hA (intervalWeight hA a ε) 0 + γ ≤
        productEigenValue (a := a) (ε := ε)
          hA ho hb hc hn hnDim WB ij) :
    Cylinder.mixedValue hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB) 0 =
        Interval.mixedValue hA (intervalWeight hA a ε) 0 ∧
      Interval.mixedValue hA (intervalWeight hA a ε) 0 + γ ≤
        Cylinder.mixedValue hA ho hb hc hn
          (productWeight (intervalWeight hA a ε) WB) 1 := by
  let W := productWeight (intervalWeight hA a ε) WB
  let J := Cylinder.mixedInclusion hA ho hb hc hn W
  let s := Cylinder.mixedSpectrum hA ho hb hc hn W
  let b := productEigenBasis (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB
  let α := Interval.mixedValue hA (intervalWeight hA a ε) 0
  have hmode_ge (ij : ℕ × ℕ) : α ≤
      productEigenValue (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB ij :=
    productEigenValue_ge_ground (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB ij
  have hgroundEigen : Variational.IsEigenfunction
      (Cylinder.mixedInclusion hA ho hb hc hn
        (productWeight (intervalWeight hA a ε) WB)) α
      (productFormVector (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB hd 0 0) := by
    simpa only [α, WeightedSobolev.convexSpectrum_zero, add_zero] using
      (productFormVector_eigen (a := a) (ε := ε)
        hA ho hb hc hn hnDim WB hd 0 0)
  have hgroundIndex := Cylinder.mixed_eigenvalue_index hA ho hb hc hn W hgroundEigen
  have hlower : α ≤ Cylinder.mixedValue hA ho hb hc hn W 0 := by
    have hu0 := Cylinder.mixedVector_eigen hA ho hb hc hn W 0
    obtain ⟨ij, hij⟩ := product_eigenvalue_eq_mode (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd hu0
    exact hij ▸ hmode_ge ij
  have hupper : Cylinder.mixedValue hA ho hb hc hn W 0 ≤ α := by
    obtain ⟨m, hm⟩ := hgroundIndex
    exact hm ▸ Cylinder.mixedValue_monotone hA ho hb hc hn W (Nat.zero_le m)
  have hzero : Cylinder.mixedValue hA ho hb hc hn W 0 = α :=
    le_antisymm hupper hlower
  refine ⟨hzero, ?_⟩
  have hu1 := Cylinder.mixedVector_eigen hA ho hb hc hn W 1
  have hne : Cylinder.mixedValue hA ho hb hc hn W 1 ≠ α := by
    intro heq
    have hu0 := Cylinder.mixedVector_eigen hA ho hb hc hn W 0
    rw [hzero] at hu0
    rw [heq] at hu1
    obtain ⟨c0, hc0⟩ := product_ground_eigenspace_of_gap (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd hγ hmode hu0
    obtain ⟨c1, hc1⟩ := product_ground_eigenspace_of_gap (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd hγ hmode hu1
    have hs0 := Cylinder.mixedVector_scalar hA ho hb hc hn W 0
    have hs1 := Cylinder.mixedVector_scalar hA ho hb hc hn W 1
    rw [hc0, map_smul, productFormVector_scalar (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd 0 0] at hs0
    rw [hc1, map_smul, productFormVector_scalar (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB hd 0 0] at hs1
    have horth := s.basis.orthonormal.inner_eq_zero (by decide : (0 : ℕ) ≠ 1)
    rw [← hs0, ← hs1, real_inner_smul_left, real_inner_smul_right] at horth
    have hc0ne : c0 ≠ 0 := by
      intro hz
      apply s.basis.orthonormal.ne_zero 0
      rw [← hs0, hz, zero_smul]
    have hc1ne : c1 ≠ 0 := by
      intro hz
      apply s.basis.orthonormal.ne_zero 1
      rw [← hs1, hz, zero_smul]
    have hinnerne : inner ℝ (b (0, 0)) (b (0, 0)) ≠ 0 :=
      (real_inner_self_pos.mpr (b.orthonormal.ne_zero (0, 0))).ne'
    exact (mul_ne_zero hc0ne (mul_ne_zero hc1ne hinnerne)) horth
  obtain ⟨ij, hij⟩ := product_eigenvalue_eq_mode (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd hu1
  have hij0 : ij ≠ (0, 0) := by
    intro hz
    subst ij
    rw [productEigenValue_ground (a := a) (ε := ε)
      hA ho hb hc hn hnDim WB] at hij
    exact hne hij.symm
  exact hij ▸ hmode hij0

end HotSpots.ProductCylinderWeight

namespace HotSpots.GaussianProductCylinder

open WeightedSobolev ProductCylinderWeight

local instance ouWeight_isProbability (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (GaussianBall.ouWeight hn).measure := by
  unfold GaussianBall.ouWeight
  exact GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn)

theorem gaussian_product_mode_gap {A a ε γ : ℝ} (hA : 0 < A)
    (hgap : γ ≤ Interval.mixedValue hA (intervalWeight hA a ε) 1 -
      Interval.mixedValue hA (intervalWeight hA a ε) 0)
    (k : ℕ) {ij : ℕ × ℕ} (hij : ij ≠ (0, 0)) :
    Interval.mixedValue hA (intervalWeight hA a ε) 0 + min γ 2 ≤
      productEigenValue (a := a) (ε := ε) hA
        (GaussianBall.ouDomain_open (k + 1))
        (GaussianBall.ouDomain_bounded (k + 1))
        (GaussianBall.ouDomain_convex (k + 1))
        (GaussianBall.ouDomain_nonempty (by omega)) (by omega)
        (GaussianBall.ouWeight (by omega)) ij := by
  apply productEigenValue_gap (a := a) (ε := ε) hA
    (GaussianBall.ouDomain_open (k + 1))
    (GaussianBall.ouDomain_bounded (k + 1))
    (GaussianBall.ouDomain_convex (k + 1))
    (GaussianBall.ouDomain_nonempty (by omega)) (by omega)
    (GaussianBall.ouWeight (by omega)) hgap
  · intro j hj
    exact GaussianBall.transverseValue_ge_two (by omega) hj
  · exact hij

theorem exists_uniform_gaussian_product_gap {A : ℝ} (hA : 0 < A) (a : ℝ) :
    ∃ ε₀ L γ₀ : ℝ, 0 < ε₀ ∧ 0 < L ∧ 0 < γ₀ ∧
      ∀ ε ∈ Icc 0 ε₀,
        Interval.mixedValue hA (intervalWeight hA a ε) 0 ≤ L ∧
        ∀ (k : ℕ) {ij : ℕ × ℕ}, ij ≠ (0, 0) →
          Interval.mixedValue hA (intervalWeight hA a ε) 0 + γ₀ ≤
            productEigenValue (a := a) (ε := ε) hA
              (GaussianBall.ouDomain_open (k + 1))
              (GaussianBall.ouDomain_bounded (k + 1))
              (GaussianBall.ouDomain_convex (k + 1))
              (GaussianBall.ouDomain_nonempty (by omega)) (by omega)
              (GaussianBall.ouWeight (by omega)) ij := by
  obtain ⟨ε₀, L, γ, hε₀, hL, hγ, hb⟩ :=
    IntervalPerturbation.uniform_mixed_gap hA a
  refine ⟨ε₀, L, min γ 2, hε₀, hL, lt_min hγ (by norm_num), ?_⟩
  intro ε hε
  have hbound := hb ε hε
  have hground : Interval.mixedValue hA (intervalWeight hA a ε) 0 ≤ L := by
    simpa only [intervalWeight, IntervalPerturbation.probabilityWeight_mixedValue] using hbound.1
  refine ⟨hground, ?_⟩
  intro k ij hij
  have hgap : γ ≤ Interval.mixedValue hA (intervalWeight hA a ε) 1 -
      Interval.mixedValue hA (intervalWeight hA a ε) 0 := by
    simpa only [intervalWeight, IntervalPerturbation.probabilityWeight_mixedValue] using hbound.2
  exact gaussian_product_mode_gap hA hgap k hij

theorem gaussian_product_ground_and_next_gap {A a ε γ : ℝ} (hA : 0 < A)
    (hγ : 0 < min γ 2)
    (hgap : γ ≤ Interval.mixedValue hA (intervalWeight hA a ε) 1 -
      Interval.mixedValue hA (intervalWeight hA a ε) 0)
    (k : ℕ) :
    let B := GaussianBall.ouDomain (k + 1)
    let WB := GaussianBall.ouWeight (by omega : 0 < k + 1)
    Cylinder.mixedValue hA (GaussianBall.ouDomain_open (k + 1))
        (GaussianBall.ouDomain_bounded (k + 1))
        (GaussianBall.ouDomain_convex (k + 1))
        (GaussianBall.ouDomain_nonempty (by omega))
        (productWeight (intervalWeight hA a ε) WB) 0 =
        Interval.mixedValue hA (intervalWeight hA a ε) 0 ∧
      Interval.mixedValue hA (intervalWeight hA a ε) 0 + min γ 2 ≤
        Cylinder.mixedValue hA (GaussianBall.ouDomain_open (k + 1))
          (GaussianBall.ouDomain_bounded (k + 1))
          (GaussianBall.ouDomain_convex (k + 1))
          (GaussianBall.ouDomain_nonempty (by omega))
          (productWeight (intervalWeight hA a ε) WB) 1 := by
  dsimp only
  apply mixed_ground_next_gap_of_modes (a := a) (ε := ε) hA
    (GaussianBall.ouDomain_open (k + 1))
    (GaussianBall.ouDomain_bounded (k + 1))
    (GaussianBall.ouDomain_convex (k + 1))
    (GaussianBall.ouDomain_nonempty (by omega)) (by omega)
    (GaussianBall.ouWeight (by omega))
    (smoothGraphDensity_convex _ (GaussianBall.ouDomain_open (k + 1))
      (GaussianBall.ouDomain_bounded (k + 1))
      (GaussianBall.ouDomain_convex (k + 1))
      (GaussianBall.ouDomain_nonempty (by omega))) hγ
  intro ij hij
  exact gaussian_product_mode_gap hA hgap k hij

end HotSpots.GaussianProductCylinder
