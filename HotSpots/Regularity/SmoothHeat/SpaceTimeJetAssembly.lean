import HotSpots.Regularity.Extension.CoordinateDifferentialLimit
import HotSpots.Heat.Gradient.SpaceTimeDifferential

/-! Time and spatial coordinate derivatives assemble into the actual
Fréchet derivative on the product space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

def jetDirection : Option (Fin d) → ℝ × Space d
  | none => timeDirection
  | some i => spatialDirection (EuclideanSpace.single i 1)

def jetCovector : Option (Fin d) → (ℝ × Space d →L[ℝ] ℝ)
  | none => ContinuousLinearMap.fst ℝ ℝ (Space d)
  | some i => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Space d))

def jetAssemble (d : ℕ) : (Option (Fin d) → ℝ) →L[ℝ] ((ℝ × Space d) →L[ℝ] ℝ) :=
  ∑ i : Option (Fin d), (ContinuousLinearMap.proj i).smulRight (jetCovector i)

theorem jetAssemble_apply (c : Option (Fin d) → ℝ) (p : ℝ × Space d) :
    jetAssemble d c p = c none * p.1 + ∑ i : Fin d, c (some i) * p.2 i := by
  simp [jetAssemble, jetCovector, Fintype.sum_option]

theorem jetAssemble_direction (c : Option (Fin d) → ℝ) (i : Option (Fin d)) :
    jetAssemble d c (jetDirection i) = c i := by
  cases i <;> simp [jetAssemble_apply, jetDirection, timeDirection, spatialDirection]

theorem jetAssemble_coordinates (L : (ℝ × Space d) →L[ℝ] ℝ) :
    jetAssemble d (fun i => L (jetDirection i)) = L := by
  apply ContinuousLinearMap.ext
  intro p
  rw [jetAssemble_apply]
  have hp : p = p.1 • jetDirection none + ∑ i : Fin d, p.2 i • jetDirection (some i) := by
    apply Prod.ext
    · simp [jetDirection, timeDirection, spatialDirection, Prod.fst_sum]
    · apply PiLp.ext
      intro j
      simp [jetDirection, timeDirection, spatialDirection, Pi.single_apply, Prod.snd_sum]
  conv_rhs => rw [hp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem uniformlyOn_finite_pi {α ι : Type*} [Fintype ι] {S : Set α}
    {f : ι → ℕ → α → ℝ} {F : ι → α → ℝ}
    (hf : ∀ i, TendstoUniformlyOn (f i) (F i) atTop S) :
    TendstoUniformlyOn (fun N x i => f i N x) (fun x i => F i x) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Filter.eventually_all.mpr (fun i => Metric.tendstoUniformlyOn_iff.mp (hf i) ε hε)] with N hN x hx
  exact (dist_pi_lt_iff hε).mpr (fun i => hN i x hx)

theorem hasFDerivAt_limit_jets {S : Set (ℝ × Space d)} (hS : IsOpen S)
    {f : ℕ → ℝ × Space d → ℝ} {F : ℝ × Space d → ℝ}
    {G : Option (Fin d) → ℝ × Space d → ℝ}
    (hf : ∀ N, DifferentiableOn ℝ (f N) S)
    (hF : ∀ x ∈ S, Tendsto (fun N => f N x) atTop (𝓝 (F x)))
    (hG : ∀ i, TendstoUniformlyOn
      (fun N x => fderiv ℝ (f N) x (jetDirection i)) (G i) atTop S)
    {x : ℝ × Space d} (hx : x ∈ S) :
    HasFDerivAt F (jetAssemble d (fun i => G i x)) x := by
  have hp := uniformlyOn_finite_pi hG
  have ht := (jetAssemble d).uniformContinuous.comp_tendstoUniformlyOn hp
  have hd : TendstoUniformlyOn (fun N x => fderiv ℝ (f N) x)
      (fun x => jetAssemble d (fun i => G i x)) atTop S := by
    simpa only [Function.comp_def, jetAssemble_coordinates] using ht
  exact hasFDerivAt_of_tendstoUniformlyOn hS hd
    (fun N x hx => ((hf N x hx).differentiableAt (hS.mem_nhds hx)).hasFDerivAt) hF hx

end HotSpots.ClassicalPDE
