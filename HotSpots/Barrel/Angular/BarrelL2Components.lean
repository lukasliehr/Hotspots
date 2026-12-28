import HotSpots.Barrel.Angular.BarrelCoordinateHilbert
import HotSpots.Barrel.Angular.L2InnerMultiplier

/-! Euclidean block inclusions and their exact L2 adjunctions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Barrel

def baseInclusion (k p : ℕ) : Space k →L[ℝ] Space (k + p) :=
  (coordinates k p).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

def fiberInclusion (k p : ℕ) : Space p →L[ℝ] Space (k + p) :=
  (coordinates k p).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)

theorem baseInclusion_coordinates (k p : ℕ) (x : Space k) :
    coordinates k p (baseInclusion k p x) = (x, 0) := (coordinates k p).apply_symm_apply _

theorem fiberInclusion_coordinates (k p : ℕ) (x : Space p) :
    coordinates k p (fiberInclusion k p x) = (0, x) := (coordinates k p).apply_symm_apply _

theorem baseInclusion_inner (k p : ℕ) (x : Space k) (z : Space (k + p)) :
    inner ℝ (baseInclusion k p x) z = inner ℝ x (baseMap k p z) := by
  rw [coordinates_inner, baseInclusion_coordinates, inner_zero_left, add_zero]
  rfl

theorem fiberInclusion_inner (k p : ℕ) (x : Space p) (z : Space (k + p)) :
    inner ℝ (fiberInclusion k p x) z = inner ℝ x (fiberMap k p z) := by
  rw [coordinates_inner, fiberInclusion_coordinates, inner_zero_left, zero_add]
  rfl

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (k p : ℕ)

def baseL2 : Lp (Space (k + p)) 2 μ →L[ℝ] Lp (Space k) 2 μ := (baseMap k p).compLpL 2 μ
def fiberL2 : Lp (Space (k + p)) 2 μ →L[ℝ] Lp (Space p) 2 μ := (fiberMap k p).compLpL 2 μ
def includeBaseL2 : Lp (Space k) 2 μ →L[ℝ] Lp (Space (k + p)) 2 μ := (baseInclusion k p).compLpL 2 μ
def includeFiberL2 : Lp (Space p) 2 μ →L[ℝ] Lp (Space (k + p)) 2 μ := (fiberInclusion k p).compLpL 2 μ

theorem baseL2_ae (G : Lp (Space (k + p)) 2 μ) : baseL2 μ k p G =ᵐ[μ] (fun z => baseMap k p (G z)) :=
  (baseMap k p).coeFn_compLpL G

theorem fiberL2_ae (G : Lp (Space (k + p)) 2 μ) : fiberL2 μ k p G =ᵐ[μ] (fun z => fiberMap k p (G z)) :=
  (fiberMap k p).coeFn_compLpL G

theorem includeBaseL2_ae (b : Lp (Space k) 2 μ) :
    includeBaseL2 μ k p b =ᵐ[μ] (fun z => baseInclusion k p (b z)) :=
  (baseInclusion k p).coeFn_compLpL b

theorem includeFiberL2_ae (g : Lp (Space p) 2 μ) :
    includeFiberL2 μ k p g =ᵐ[μ] (fun z => fiberInclusion k p (g z)) :=
  (fiberInclusion k p).coeFn_compLpL g

theorem includeBaseL2_inner (b : Lp (Space k) 2 μ) (G : Lp (Space (k + p)) 2 μ) :
    inner ℝ (includeBaseL2 μ k p b) G = inner ℝ b (baseL2 μ k p G) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeBaseL2_ae μ k p b, baseL2_ae μ k p G] with x hb hG
  rw [hb, hG, baseInclusion_inner]

theorem includeFiberL2_inner (g : Lp (Space p) 2 μ) (G : Lp (Space (k + p)) 2 μ) :
    inner ℝ (includeFiberL2 μ k p g) G = inner ℝ g (fiberL2 μ k p G) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [includeFiberL2_ae μ k p g, fiberL2_ae μ k p G] with x hg hG
  rw [hg, hG, fiberInclusion_inner]

theorem baseL2_join (b : Lp (Space k) 2 μ) (g : Lp (Space p) 2 μ) :
    baseL2 μ k p (includeBaseL2 μ k p b + includeFiberL2 μ k p g) = b := by
  apply Lp.ext
  filter_upwards [baseL2_ae μ k p (includeBaseL2 μ k p b + includeFiberL2 μ k p g),
    Lp.coeFn_add (includeBaseL2 μ k p b) (includeFiberL2 μ k p g),
    includeBaseL2_ae μ k p b, includeFiberL2_ae μ k p g] with x h hs hb hg
  rw [h, hs, Pi.add_apply, hb, hg, map_add, baseMap_apply, baseMap_apply,
    baseInclusion_coordinates, fiberInclusion_coordinates, add_zero]

theorem fiberL2_join (b : Lp (Space k) 2 μ) (g : Lp (Space p) 2 μ) :
    fiberL2 μ k p (includeBaseL2 μ k p b + includeFiberL2 μ k p g) = g := by
  apply Lp.ext
  filter_upwards [fiberL2_ae μ k p (includeBaseL2 μ k p b + includeFiberL2 μ k p g),
    Lp.coeFn_add (includeBaseL2 μ k p b) (includeFiberL2 μ k p g),
    includeBaseL2_ae μ k p b, includeFiberL2_ae μ k p g] with x h hs hb hg
  rw [h, hs, Pi.add_apply, hb, hg, map_add, fiberMap_apply, fiberMap_apply,
    baseInclusion_coordinates, fiberInclusion_coordinates, zero_add]

end HotSpots.Barrel
