import HotSpots.Barrel.OuterTrace.BarrelRayEndpointBound

/-! The explicit endpoint formula is linear on actual product L2 data.
Its integral form also proves invariance under almost-everywhere changes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
  {p : ℕ} [NeZero p] (hp : 0 < p)

include hp in
theorem ray_half_sections {f : ℝ × β → ℝ} (hf : MemLp f 2 ((beta p).prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun s => f (s, y)) 2 (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
  L2Sections.memLp_left_ae
    (hf.of_measure_le_smul (raySlabConstant_ne_top hp (by norm_num : (0 : ℝ) < 1 / 2))
      (raySlab_dominated ν hp (by norm_num : (0 : ℝ) < 1 / 2)))

include hp in
theorem rayEndpoint_congr {f g f' g' : ℝ × β → ℝ}
    (hf : f =ᵐ[(beta p).prod ν] f') (hg : g =ᵐ[(beta p).prod ν] g') :
    rayEndpoint f g =ᵐ[ν] rayEndpoint f' g' := by
  filter_upwards [ray_ae_sections ν hp (by norm_num : (0 : ℝ) < 1 / 2) hf,
    ray_ae_sections ν hp (by norm_num : (0 : ℝ) < 1 / 2) hg] with y hy hgy
  unfold rayEndpoint RealLine.rightEndpointOn
  rw [integral_congr_ae hy]
  congr 2
  exact integral_congr_ae (hgy.mono fun s hs => congrArg (fun t => (s - 1 / 2) * t) hs)

include hp in
theorem rayEndpoint_add {f g f' g' : ℝ × β → ℝ}
    (hf : MemLp f 2 ((beta p).prod ν)) (hg : MemLp g 2 ((beta p).prod ν))
    (hf' : MemLp f' 2 ((beta p).prod ν)) (hg' : MemLp g' 2 ((beta p).prod ν)) :
    rayEndpoint (f + f') (g + g') =ᵐ[ν] (rayEndpoint f g + rayEndpoint f' g') := by
  have hc : MemLp (fun s : ℝ => s - 1 / 2) 2 (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
    RealLine.continuous_memLp_interval (continuous_id.sub continuous_const).continuousOn
  filter_upwards [ray_half_sections ν hp hf, ray_half_sections ν hp hg,
    ray_half_sections ν hp hf', ray_half_sections ν hp hg'] with y hfy hgy hfy' hgy'
  have hi := hfy.integrable (by norm_num)
  have hi' := hfy'.integrable (by norm_num)
  have hgi : Integrable (fun s => (s - 1 / 2) * g (s, y))
      (volume.restrict (Ioo (1 / 2 : ℝ) 1)) := hc.integrable_mul hgy
  have hgi' : Integrable (fun s => (s - 1 / 2) * g' (s, y))
      (volume.restrict (Ioo (1 / 2 : ℝ) 1)) := hc.integrable_mul hgy'
  simp only [rayEndpoint, RealLine.rightEndpointOn, Pi.add_apply, mul_add,
    integral_add hi hi', integral_add hgi hgi']
  ring

theorem rayEndpoint_smul (c : ℝ) (f g : ℝ × β → ℝ) :
    rayEndpoint (c • f) (c • g) = c • rayEndpoint f g := by
  funext y
  unfold rayEndpoint RealLine.rightEndpointOn
  simp only [Pi.smul_apply, smul_eq_mul]
  have he : (fun s => (s - 1 / 2) * (c * g (s, y))) =
      (fun s => c * ((s - 1 / 2) * g (s, y))) := by funext s; ring
  rw [he, integral_const_mul, integral_const_mul]
  ring

end HotSpots.Barrel
