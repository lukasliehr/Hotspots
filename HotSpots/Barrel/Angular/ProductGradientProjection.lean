import HotSpots.Barrel.Angular.BarrelL2Components
import HotSpots.Barrel.Angular.ProductL2Projection

/-! An orthogonal projection of vector fields onto angularly constant base
components and angularly constant coefficients of a unit radial field. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProductGradient

open Barrel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν]

def baseAverage (k p : ℕ) : Lp (Space (k + p)) 2 (μ.prod ν) →L[ℝ] Lp (Space k) 2 μ :=
  (ProductAverage.averageMap μ ν).comp (baseL2 (μ.prod ν) k p)

variable {p : ℕ} (D : α × β → Space p) (hD : AEStronglyMeasurable D (μ.prod ν))
  (hunit : ∀ᵐ z ∂μ.prod ν, ‖D z‖ = 1)

def radialRead : Lp (Space p) 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  L2InnerMultiplier.map D hD zero_le_one (hunit.mono fun _ h => h.le)

def radialWrite : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp (Space p) 2 (μ.prod ν) :=
  L2VectorMultiplier.map D hD zero_le_one (hunit.mono fun _ h => h.le)

omit [SFinite μ] [IsProbabilityMeasure ν] in
theorem radialRead_write (f : Lp ℝ 2 (μ.prod ν)) :
    radialRead μ ν D hD hunit (radialWrite μ ν D hD hunit f) = f :=
  L2InnerMultiplier.inner_multiplication D hD zero_le_one (hunit.mono fun _ h => h.le) hunit f

omit [SFinite μ] [IsProbabilityMeasure ν] in
theorem radialWrite_inner (f : Lp ℝ 2 (μ.prod ν)) (G : Lp (Space p) 2 (μ.prod ν)) :
    inner ℝ (radialWrite μ ν D hD hunit f) G = inner ℝ f (radialRead μ ν D hD hunit G) :=
  L2InnerMultiplier.multiplication_inner D hD zero_le_one (hunit.mono fun _ h => h.le) f G

def radialAverage (k : ℕ) : Lp (Space (k + p)) 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 μ :=
  (ProductAverage.averageMap μ ν).comp
    ((radialRead μ ν D hD hunit).comp (fiberL2 (μ.prod ν) k p))

def projection (k : ℕ) : Lp (Space (k + p)) 2 (μ.prod ν) →L[ℝ] Lp (Space (k + p)) 2 (μ.prod ν) :=
  (includeBaseL2 (μ.prod ν) k p).comp
    ((ProductAverage.liftMap μ ν).comp (baseAverage μ ν k p)) +
  (includeFiberL2 (μ.prod ν) k p).comp
    ((radialWrite μ ν D hD hunit).comp
      ((ProductAverage.liftMap μ ν).comp (radialAverage μ ν D hD hunit k)))

theorem projection_apply (k : ℕ) (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    projection μ ν D hD hunit k G =
      includeBaseL2 (μ.prod ν) k p (ProductAverage.liftMap μ ν (baseAverage μ ν k p G)) +
      includeFiberL2 (μ.prod ν) k p (radialWrite μ ν D hD hunit
        (ProductAverage.liftMap μ ν (radialAverage μ ν D hD hunit k G))) := rfl

theorem baseAverage_projection (k : ℕ) (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    baseAverage μ ν k p (projection μ ν D hD hunit k G) = baseAverage μ ν k p G := by
  change ProductAverage.averageMap μ ν (baseL2 (μ.prod ν) k p _) = _
  rw [projection_apply, baseL2_join, ProductAverage.average_lift]

theorem radialAverage_projection (k : ℕ) (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    radialAverage μ ν D hD hunit k (projection μ ν D hD hunit k G) =
      radialAverage μ ν D hD hunit k G := by
  change ProductAverage.averageMap μ ν (radialRead μ ν D hD hunit (fiberL2 (μ.prod ν) k p _)) = _
  rw [projection_apply, fiberL2_join, radialRead_write, ProductAverage.average_lift]

theorem projection_idempotent (k : ℕ) (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    projection μ ν D hD hunit k (projection μ ν D hD hunit k G) = projection μ ν D hD hunit k G := by
  rw [projection_apply, baseAverage_projection, radialAverage_projection]
  rfl

theorem projection_inner (k : ℕ) (F G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    inner ℝ (projection μ ν D hD hunit k F) G =
      inner ℝ (baseAverage μ ν k p F) (baseAverage μ ν k p G) +
      inner ℝ (radialAverage μ ν D hD hunit k F) (radialAverage μ ν D hD hunit k G) := by
  rw [projection_apply, inner_add_left, includeBaseL2_inner, includeFiberL2_inner,
    radialWrite_inner, ProductAverage.lift_average_inner, ProductAverage.lift_average_inner]
  rfl

theorem projection_orthogonal (k : ℕ) (F G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    inner ℝ (projection μ ν D hD hunit k F) (G - projection μ ν D hD hunit k G) = 0 := by
  rw [projection_inner, map_sub, map_sub, baseAverage_projection, radialAverage_projection,
    sub_self, sub_self, inner_zero_right, inner_zero_right, add_zero]

theorem projection_norm_square_split (k : ℕ) (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    ‖G‖ ^ 2 = ‖projection μ ν D hD hunit k G‖ ^ 2 + ‖G - projection μ ν D hD hunit k G‖ ^ 2 := by
  have h := norm_add_sq_real (projection μ ν D hD hunit k G) (G - projection μ ν D hD hunit k G)
  have he : projection μ ν D hD hunit k G + (G - projection μ ν D hD hunit k G) = G := by abel
  rw [he, projection_orthogonal, mul_zero, add_zero] at h
  exact h

theorem projection_norm_le (k : ℕ) (G : Lp (Space (k + p)) 2 (μ.prod ν)) :
    ‖projection μ ν D hD hunit k G‖ ≤ ‖G‖ := by
  have h := projection_norm_square_split μ ν D hD hunit k G
  nlinarith [sq_nonneg ‖G - projection μ ν D hD hunit k G‖,
    norm_nonneg G, norm_nonneg (projection μ ν D hD hunit k G)]

end HotSpots.ProductGradient
