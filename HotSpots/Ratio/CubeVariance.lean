import HotSpots.Barrel.HeatLift.ProductCylinderFiberSections
import HotSpots.Core.SpectralGap.ProductVariance
import HotSpots.Barrel.Angular.ProductL2Average
import HotSpots.Core.Interval.IntervalFirstCosine

/-! The sharp variance bound on the standard unit cube, proved by
tensorizing the actual interval bound through genuine weak sections. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.Cube

open ProbabilityVariance ProductCylinder ProductAverage Barrel

/-- The standard cube, recursively split into its first coordinate and tail. -/
def domain : (d : ℕ) → Set (Space d)
  | 0 => univ
  | d + 1 => ProductCylinder.domain (domain d) (Interval.domain 1)

theorem domain_zero : domain 0 = (univ : Set (Space 0)) := rfl

theorem domain_succ (d : ℕ) :
    domain (d + 1) = ProductCylinder.domain (domain d) (Interval.domain 1) := rfl

/-- Coordinate-wise description of the recursively split cube. -/
def standardDomain (d : ℕ) : Set (Space d) :=
  {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

theorem domain_eq_standard : ∀ d : ℕ, domain d = standardDomain d
  | 0 => by
      ext x
      simp [domain, standardDomain]
  | d + 1 => by
      rw [domain_succ, domain_eq_standard d]
      ext x
      constructor
      · intro hx i
        change (Barrel.coordinates d 1 x).1 ∈ standardDomain d ∧
          (Barrel.coordinates d 1 x).2 ∈ Interval.domain 1 at hx
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hlast := hx.2
          change RealLine.coordinate (Barrel.coordinates d 1 x).2 ∈ Ioo (0 : ℝ) 1 at hlast
          change (Barrel.coordinates d 1 x).2 0 ∈ Ioo (0 : ℝ) 1 at hlast
          convert hlast using 1 <;> rfl
        · change x (Fin.castAdd 1 j) ∈ Ioo (0 : ℝ) 1
          exact hx.1 j
      · intro hx
        change (Barrel.coordinates d 1 x).1 ∈ standardDomain d ∧
          (Barrel.coordinates d 1 x).2 ∈ Interval.domain 1
        constructor
        · intro j
          exact hx (Fin.castAdd 1 j)
        · change RealLine.coordinate (Barrel.coordinates d 1 x).2 ∈ Ioo (0 : ℝ) 1
          change (Barrel.coordinates d 1 x).2 0 ∈ Ioo (0 : ℝ) 1
          convert hx (Fin.last d) using 1 <;> rfl

theorem interval_volume_one : volume (Interval.domain 1) = 1 := by
  have h := (RealLine.coordinate_restrict (Ioo 0 1)).measure_preimage_emb
    RealLine.coordinate.toHomeomorph.measurableEmbedding univ
  simpa [Interval.domain, Real.volume_Ioo] using h

theorem volume_one : ∀ d : ℕ, volume (domain d) = 1
  | 0 => by
      rw [domain_zero, volume_euclideanSpace_eq_dirac]
      simp
  | d + 1 => by
      have h := (ProductCylinder.coordinates_restrict (domain d) (Interval.domain 1)).measure_preimage_emb
        (Barrel.coordinates d 1).toHomeomorph.measurableEmbedding univ
      rw [← univ_prod_univ, Measure.prod_prod] at h
      simpa [domain_succ, interval_volume_one, volume_one d] using h

instance probabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (domain d)) where
  measure_univ := by simp [volume_one]

theorem domain_open : ∀ d : ℕ, IsOpen (domain d)
  | 0 => isOpen_univ
  | d + 1 => ProductCylinder.domain_open (domain_open d) (Interval.domain_open 1)

theorem domain_bounded : ∀ d : ℕ, Bornology.IsBounded (domain d)
  | 0 => by
      have h : (univ : Set (Space 0)) = {0} := by
        ext x
        simp only [mem_univ, mem_singleton_iff, true_iff]
        exact Subsingleton.elim _ _
      rw [domain_zero, h]
      exact Bornology.isBounded_singleton
  | d + 1 => ProductCylinder.domain_bounded (domain_bounded d) (Interval.domain_bounded 1)

theorem domain_convex : ∀ d : ℕ, Convex ℝ (domain d)
  | 0 => convex_univ
  | d + 1 => ProductCylinder.domain_convex (domain_convex d) (Interval.domain_convex 1)

theorem domain_nonempty : ∀ d : ℕ, (domain d).Nonempty
  | 0 => univ_nonempty
  | d + 1 => ProductCylinder.domain_nonempty (domain_nonempty d) (Interval.domain_nonempty zero_lt_one)

theorem boundedConvexDomain (d : ℕ) : IsBoundedConvexDomain (domain d) :=
  ⟨domain_nonempty d, domain_open d, domain_bounded d, domain_convex d⟩

/-- The sharp cube constant `pi^{-2}` in an unambiguous real form. -/
def varianceConstant : ℝ := (Real.pi ^ 2)⁻¹

theorem varianceConstant_nonneg : 0 ≤ varianceConstant := by
  exact inv_nonneg.mpr (sq_nonneg Real.pi)

def HasRawVarianceBound {d : ℕ} (D : Set (Space d)) (C : ℝ) : Prop :=
  ∀ (f : Space d → ℝ) (G : Space d → Space d), HasH1Gradient D f G →
    variance (volume.restrict D) f ≤ C * ∫ x in D, ‖G x‖ ^ 2

theorem zero_variance_bound : HasRawVarianceBound (domain 0) varianceConstant := by
  intro f G _h
  have hf : f = fun _ => f 0 := by
    funext x
    exact congrArg f (Subsingleton.elim x 0)
  rw [hf]
  unfold variance
  simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
    volume_one, ENNReal.toReal_one, one_smul, sub_self]
  exact mul_nonneg varianceConstant_nonneg (integral_nonneg fun _ => sq_nonneg _)

theorem interval_oneWeight_measure :
    (Interval.oneWeight (A := 1) zero_lt_one).measure =
      volume.restrict (Interval.domain 1) := by
  change (volume.restrict (Interval.domain 1)).withDensity
    (fun x => (((Interval.oneWeight (A := 1) zero_lt_one).density x : ℝ≥0) : ℝ≥0∞)) = _
  calc
    _ = (volume.restrict (Interval.domain 1)).withDensity (fun _ => 1) := by
      apply withDensity_congr_ae
      have h := Interval.continuousWeight_density zero_lt_one (fun _ : ℝ => 1)
        (by fun_prop) (by intros; norm_num)
      filter_upwards [h] with x hx
      have hr : ((Interval.oneWeight (A := 1) zero_lt_one).density x : ℝ) = 1 := by
        simpa only [Interval.oneWeight] using hx
      exact_mod_cast hr
    _ = _ := by simp

theorem interval_normalized_measure :
    let W := Interval.oneWeight (A := 1) zero_lt_one
    let hD : volume.restrict (Interval.domain 1) ≠ 0 :=
      open_domain_measure_ne_zero (Interval.domain_open 1) (Interval.domain_nonempty zero_lt_one)
    (W.normalize hD).measure = volume.restrict (Interval.domain 1) := by
  dsimp only
  rw [BoundedWeight.measure_normalize, interval_oneWeight_measure]
  simp [interval_volume_one]

theorem interval_variance_bound :
    HasRawVarianceBound (Interval.domain 1) varianceConstant := by
  let W := Interval.oneWeight (A := 1) zero_lt_one
  let hD : volume.restrict (Interval.domain 1) ≠ 0 :=
    open_domain_measure_ne_zero (Interval.domain_open 1) (Interval.domain_nonempty zero_lt_one)
  have h := Interval.sharp_uniform_variance_bound (A := 1) zero_lt_one
  intro f G hfg
  have hb := h f G hfg
  rw [show (W.normalize hD).measure = volume.restrict (Interval.domain 1) from interval_normalized_measure] at hb
  simpa only [one_pow, one_div, varianceConstant] using hb

instance intervalProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Interval.domain 1)) where
  measure_univ := by simp [interval_volume_one]

/-- Averaging genuine weak base sections preserves the full weak-gradient
identity, with the averaged base gradient. -/
theorem average_hasH1Gradient {k p : ℕ} {D : Set (Space k)} {B : Set (Space p)}
    [IsProbabilityMeasure (volume.restrict B)]
    {F : Space k × Space p → ℝ} {H : Space k × Space p → Space k}
    (hF : MemLp F 2 ((volume.restrict D).prod (volume.restrict B)))
    (hH : MemLp H 2 ((volume.restrict D).prod (volume.restrict B)))
    (hsections : ∀ᵐ y ∂volume.restrict B,
      HasH1Gradient D (fun x => F (x,y)) (fun x => H (x,y))) :
    HasH1Gradient D (ProductAverage.average (volume.restrict B) F)
      (ProductAverage.average (volume.restrict B) H) := by
  let μ := volume.restrict D
  let ν := volume.restrict B
  refine ⟨ProductAverage.average_memLp μ ν hF,
    ProductAverage.average_memLp μ ν hH, ?_⟩
  intro φ hφ hc hs v
  have htl : MemLp (fun q : Space k × Space p => fderiv ℝ φ q.1 v) 2 (μ.prod ν) :=
    (test_fderiv_memLp (K := D) hφ hc v).comp_measurePreserving
      (measurePreserving_fst (ν := ν))
  have htr : MemLp (fun q : Space k × Space p => φ q.1) 2 (μ.prod ν) :=
    (test_memLp (K := D) hφ hc).comp_measurePreserving
      (measurePreserving_fst (ν := ν))
  have hleft : Integrable (fun q => F q * fderiv ℝ φ q.1 v) (μ.prod ν) :=
    hF.integrable_mul htl
  have hright : Integrable (fun q => inner ℝ (H q) v * φ q.1) (μ.prod ν) :=
    (hH.inner_const v).integrable_mul htr
  have hsec :
      (∫ y, (∫ x, F (x,y) * fderiv ℝ φ x v ∂μ) ∂ν) =
        -(∫ y, (∫ x, inner ℝ (H (x,y)) v * φ x ∂μ) ∂ν) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hsections] with y hy
    exact hy.2.2 φ hφ hc hs v
  have hi : (fun x => ∫ y, inner ℝ (H (x,y)) v ∂ν) =ᵐ[μ]
      (fun x => inner ℝ (ProductAverage.average ν H x) v) := by
    filter_upwards [ProductAverage.memLp_sections μ ν hH] with x hx
    calc
      (∫ y, inner ℝ (H (x,y)) v ∂ν) = ∫ y, inner ℝ v (H (x,y)) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)
      _ = inner ℝ v (∫ y, H (x,y) ∂ν) := integral_inner (hx.integrable (by norm_num)) v
      _ = inner ℝ (ProductAverage.average ν H x) v := real_inner_comm _ _
  calc
    (∫ x in D, ProductAverage.average ν F x * fderiv ℝ φ x v) =
        ∫ x, (∫ y, F (x,y) * fderiv ℝ φ x v ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ProductAverage.memLp_sections μ ν hF] with x hx
      change (∫ y, F (x,y) ∂ν) * fderiv ℝ φ x v = _
      rw [← integral_mul_const]
    _ = ∫ q, F q * fderiv ℝ φ q.1 v ∂μ.prod ν :=
      (integral_prod _ hleft).symm
    _ = ∫ y, (∫ x, F (x,y) * fderiv ℝ φ x v ∂μ) ∂ν :=
      integral_prod_symm _ hleft
    _ = -(∫ y, (∫ x, inner ℝ (H (x,y)) v * φ x ∂μ) ∂ν) := hsec
    _ = -(∫ q, inner ℝ (H q) v * φ q.1 ∂μ.prod ν) := by
      rw [integral_prod_symm _ hright]
    _ = -(∫ x, (∫ y, inner ℝ (H (x,y)) v * φ x ∂ν) ∂μ) := by
      rw [integral_prod _ hright]
    _ = -(∫ x in D, inner ℝ (ProductAverage.average ν H x) v * φ x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hi] with x hx
      rw [← hx, integral_mul_const]

/-- Tensorization of equal variance constants on two Euclidean factors,
proved on the original full weak-gradient predicate. -/
theorem product_variance_bound {k p : ℕ} {D : Set (Space k)} {B : Set (Space p)}
    [IsProbabilityMeasure (volume.restrict D)]
    [IsProbabilityMeasure (volume.restrict B)]
    (hD : IsBoundedConvexDomain D) (hB : IsBoundedConvexDomain B)
    {C : ℝ} (hC : 0 ≤ C)
    (hVD : HasRawVarianceBound D C) (hVB : HasRawVarianceBound B C) :
    HasRawVarianceBound (ProductCylinder.domain D B) C := by
  intro f G hfg
  let μ := volume.restrict D
  let ν := volume.restrict B
  let F : Space k × Space p → ℝ := fun q => f (ProductCylinder.point k p q)
  let Hbase : Space k × Space p → Space k :=
    fun q => baseMap k p (G (ProductCylinder.point k p q))
  let Hfiber : Space k × Space p → Space p :=
    fun q => fiberMap k p (G (ProductCylinder.point k p q))
  have hpoint := ProductCylinder.point_restrict D B
  have hF : MemLp F 2 (μ.prod ν) := hfg.1.comp_measurePreserving hpoint
  have hG : MemLp (fun q => G (ProductCylinder.point k p q)) 2 (μ.prod ν) :=
    hfg.2.1.comp_measurePreserving hpoint
  have hHb : MemLp Hbase 2 (μ.prod ν) := (baseMap k p).comp_memLp' hG
  have hHf : MemLp Hfiber 2 (μ.prod ν) := (fiberMap k p).comp_memLp' hG
  have hAvg : MemLp (ProductAverage.average ν F) 2 μ :=
    ProductAverage.average_memLp μ ν hF
  have hbaseSections : ∀ᵐ y ∂ν,
      HasH1Gradient D (fun x => F (x,y)) (fun x => Hbase (x,y)) := by
    simpa only [F, Hbase, μ, ν] using ProductCylinder.weak_pair_base_sections hD hB hfg
  have hAvgWeak : HasH1Gradient D (ProductAverage.average ν F)
      (ProductAverage.average ν Hbase) :=
    average_hasH1Gradient hF hHb hbaseSections
  have hBaseRaw := hVD _ _ hAvgWeak
  have hJensen := ProductAverage.average_square_bound μ ν hHb
  have hBase : variance μ (ProductAverage.average ν F) ≤
      C * ∫ q, ‖Hbase q‖ ^ 2 ∂μ.prod ν :=
    hBaseRaw.trans (mul_le_mul_of_nonneg_left hJensen hC)
  have hfiberSections : ∀ᵐ x ∂μ,
      HasH1Gradient B (fun y => F (x,y)) (fun y => Hfiber (x,y)) := by
    simpa only [F, Hfiber, μ, ν] using ProductCylinder.weak_pair_fiber_sections hD hB hfg
  have hFiberPoint : ∀ᵐ x ∂μ,
      variance ν (fun y => F (x,y)) ≤ C * ∫ y, ‖Hfiber (x,y)‖ ^ 2 ∂ν := by
    filter_upwards [hfiberSections] with x hx
    exact hVB _ _ hx
  have hFiberVarInt : Integrable (fun x => variance ν (fun y => F (x,y))) μ :=
    ProbabilityVariance.fiber_variance_integrable hF.integrable_sq hAvg.integrable_sq
  have hFiberEnergyInt : Integrable (fun x => ∫ y, ‖Hfiber (x,y)‖ ^ 2 ∂ν) μ :=
    hHf.norm.integrable_sq.integral_prod_left
  have hFiber : (∫ x, variance ν (fun y => F (x,y)) ∂μ) ≤
      C * ∫ q, ‖Hfiber q‖ ^ 2 ∂μ.prod ν := by
    calc
      _ ≤ ∫ x, C * (∫ y, ‖Hfiber (x,y)‖ ^ 2 ∂ν) ∂μ :=
        integral_mono_ae hFiberVarInt (hFiberEnergyInt.const_mul C) hFiberPoint
      _ = C * ∫ x, (∫ y, ‖Hfiber (x,y)‖ ^ 2 ∂ν) ∂μ := by
        rw [integral_const_mul]
      _ = _ := by rw [integral_prod _ hHf.norm.integrable_sq]
  have hdecomp := ProbabilityVariance.product_variance
    (hF.integrable (by norm_num)) hF.integrable_sq hAvg.integrable_sq
  have hProduct : variance (μ.prod ν) F ≤
      C * ((∫ q, ‖Hbase q‖ ^ 2 ∂μ.prod ν) +
        ∫ q, ‖Hfiber q‖ ^ 2 ∂μ.prod ν) := by
    rw [hdecomp]
    calc
      _ ≤ C * (∫ q, ‖Hfiber q‖ ^ 2 ∂μ.prod ν) +
          C * (∫ q, ‖Hbase q‖ ^ 2 ∂μ.prod ν) := add_le_add hFiber hBase
      _ = _ := by ring
  have hBaseInt : Integrable (fun q => ‖Hbase q‖ ^ 2) (μ.prod ν) := hHb.norm.integrable_sq
  have hFiberInt : Integrable (fun q => ‖Hfiber q‖ ^ 2) (μ.prod ν) := hHf.norm.integrable_sq
  have hsplit :
      (∫ q, ‖Hbase q‖ ^ 2 ∂μ.prod ν) + (∫ q, ‖Hfiber q‖ ^ 2 ∂μ.prod ν) =
        ∫ q, ‖G (ProductCylinder.point k p q)‖ ^ 2 ∂μ.prod ν := by
    rw [← integral_add hBaseInt hFiberInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by
      symm
      exact coordinates_norm_square k p (G (ProductCylinder.point k p q))
  have hvariance : variance (volume.restrict (ProductCylinder.domain D B)) f =
      variance (μ.prod ν) F := by
    unfold variance
    rw [← hpoint.integral_comp (ProductCylinder.point k p).toHomeomorph.measurableEmbedding
        (fun z => f z ^ 2),
      ← hpoint.integral_comp (ProductCylinder.point k p).toHomeomorph.measurableEmbedding f]
  have henergy : (∫ z in ProductCylinder.domain D B, ‖G z‖ ^ 2) =
      ∫ q, ‖G (ProductCylinder.point k p q)‖ ^ 2 ∂μ.prod ν := by
    rw [← hpoint.integral_comp (ProductCylinder.point k p).toHomeomorph.measurableEmbedding
      (fun z => ‖G z‖ ^ 2)]
  rw [hvariance, henergy, ← hsplit]
  exact hProduct

theorem variance_bound : ∀ d : ℕ, HasRawVarianceBound (domain d) varianceConstant
  | 0 => zero_variance_bound
  | d + 1 => product_variance_bound (boundedConvexDomain d)
      ⟨Interval.domain_nonempty zero_lt_one, Interval.domain_open 1,
        Interval.domain_bounded 1, Interval.domain_convex 1⟩
      varianceConstant_nonneg (variance_bound d) interval_variance_bound

/-- Every actual weak pair on the standard unit cube has sharp variance
constant `pi^{-2}`. The cube integral is already its mean because its
Lebesgue volume is one. -/
theorem sharp_variance {d : ℕ} (_hd : 1 ≤ d)
    {f : Space d → ℝ} {G : Space d → Space d} (hfg : HasH1Gradient (domain d) f G) :
    (∫ x in domain d, |f x - ∫ y in domain d, f y| ^ 2) ≤
      varianceConstant * ∫ x in domain d, ‖G x‖ ^ 2 := by
  have h := variance_bound d f G hfg
  rw [variance_eq_centered hfg.1] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Coordinate-wise form of `sharp_variance`: this is exactly
`Q_d = {x | 0 < x_i < 1 for every i}`. -/
theorem sharp_variance_standard {d : ℕ} (_hd : 1 ≤ d)
    {f : Space d → ℝ} {G : Space d → Space d}
    (hfg : HasH1Gradient (standardDomain d) f G) :
    (∫ x in standardDomain d, |f x - ∫ y in standardDomain d, f y| ^ 2) ≤
      varianceConstant * ∫ x in standardDomain d, ‖G x‖ ^ 2 := by
  rw [← domain_eq_standard] at hfg ⊢
  exact sharp_variance _hd hfg

end HotSpots.Cube
