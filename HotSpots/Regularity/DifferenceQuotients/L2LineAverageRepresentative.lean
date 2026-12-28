import HotSpots.Regularity.DifferenceQuotients.L2TranslationAverage
import HotSpots.Barrel.Angular.ProductL2Projection

/-! Fubini and Jensen identify the L2 line average with the actual scalar
integral on almost every line. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Translation
variable {d : ℕ}

def unitInterval : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance unitInterval_probability : IsProbabilityMeasure unitInterval := by
  constructor
  simp [unitInterval, Real.volume_Ioc]

theorem line_sample_preserving (v : Space d) (h : ℝ) :
    MeasurePreserving (fun z : Space d × ℝ => z.1 + (z.2 * h) • v)
      (volume.prod unitInterval) volume := by
  have hs : MeasurePreserving (fun z : ℝ × Space d => (z.1, z.2 + (z.1 * h) • v))
      (unitInterval.prod volume) (unitInterval.prod volume) :=
    (MeasurePreserving.id unitInterval).skew_product (by fun_prop)
      (Eventually.of_forall fun θ => (measurePreserving_add_right volume ((θ * h) • v)).map_eq)
  exact measurePreserving_snd.comp (hs.comp Measure.measurePreserving_swap)

def lineLift (G : Scalar d) (v : Space d) (h : ℝ) :
    Lp ℝ 2 ((volume : Measure (Space d)).prod unitInterval) :=
  Lp.compMeasurePreserving _ (line_sample_preserving v h) G

theorem lineLift_ae (G : Scalar d) (v : Space d) (h : ℝ) :
    lineLift G v h =ᵐ[volume.prod unitInterval] (fun z => G (z.1 + (z.2 * h) • v)) :=
  Lp.coeFn_compMeasurePreserving G (line_sample_preserving v h)

theorem lineLift_norm (G : Scalar d) (v : Space d) (h : ℝ) : ‖lineLift G v h‖ = ‖G‖ :=
  Lp.norm_compMeasurePreserving G (line_sample_preserving v h)

theorem line_sample_memLp (G : Scalar d) (v : Space d) (h : ℝ) :
    MemLp (fun z : Space d × ℝ => G (z.1 + (z.2 * h) • v)) 2 (volume.prod unitInterval) :=
  (Lp.memLp G).comp_measurePreserving (line_sample_preserving v h)

theorem inner_averageMap_lineLift (G F : Scalar d) (v : Space d) (h : ℝ) :
    inner ℝ F (ProductAverage.averageMap volume unitInterval (lineLift G v h)) =
      ∫ θ in (0 : ℝ)..1, inner ℝ F (translate G (-(θ * h) • v)) := by
  let L := ProductAverage.liftMap volume unitInterval F
  have he : (fun z => inner ℝ (L z) (lineLift G v h z)) =ᵐ[volume.prod unitInterval]
      (fun z : Space d × ℝ => inner ℝ (F z.1) (G (z.1 + (z.2 * h) • v))) := by
    filter_upwards [ProductAverage.liftMap_ae volume unitInterval F, lineLift_ae G v h]
      with z hf hg
    rw [hg]
    change inner ℝ (ProductAverage.liftMap volume unitInterval F z) _ = _
    rw [hf]
  have hi := (L2.integrable_inner (𝕜 := ℝ) L (lineLift G v h)).congr he
  rw [← ProductAverage.lift_average_inner, L2.inner_def, integral_congr_ae he,
    integral_prod_symm _ hi, intervalIntegral.integral_of_le zero_le_one]
  change (∫ θ, ∫ x, inner ℝ (F x) (G (x + (θ * h) • v)) ∂volume ∂unitInterval) = _
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [translate_ae G (-(θ * h) • v)] with x hx
  rw [hx]
  simp only [neg_smul, sub_neg_eq_add]

theorem averageMap_lineLift (G : Scalar d) (v : Space d) (h : ℝ) :
    ProductAverage.averageMap volume unitInterval (lineLift G v h) = lineAverage G v h := by
  apply ext_inner_left ℝ
  intro F
  rw [inner_averageMap_lineLift, inner_lineAverage]

theorem lineAverage_ae (G : Scalar d) (v : Space d) (h : ℝ) :
    lineAverage G v h =ᵐ[volume]
      (fun x => ∫ θ in (0 : ℝ)..1, G (x + (θ * h) • v)) := by
  rw [← averageMap_lineLift]
  have ha := (ProductAverage.averageMap_ae volume unitInterval (lineLift G v h)).trans
    (ProductAverage.average_congr volume unitInterval (lineLift_ae G v h))
  simpa only [ProductAverage.average, unitInterval, intervalIntegral.integral_of_le zero_le_one] using! ha

theorem lineAverage_jensen (G : Scalar d) (v : Space d) (h : ℝ) :
    ∀ᵐ x ∂volume, ‖lineAverage G v h x‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, ‖G (x + (θ * h) • v)‖ ^ 2 := by
  have hj := ProductAverage.average_jensen_ae volume unitInterval (line_sample_memLp G v h)
  filter_upwards [hj, lineAverage_ae G v h] with x hx he
  rw [he]
  simpa only [ProductAverage.average, unitInterval, intervalIntegral.integral_of_le zero_le_one] using hx

end HotSpots.L2Translation
