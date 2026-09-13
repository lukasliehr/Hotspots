import HotSpots.Foundations.DirichletInverse

/-! The constructed zero-boundary Poisson inverse, its exact weak identity,
uniqueness, order preservation, and sharp energy and scalar norm bounds. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Dirichlet
open WeightedSobolev
private theorem sqrt_energy_bound {E a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ)
    (he : E ≤ a ^ 2 / κ) : Real.sqrt E ≤ a / Real.sqrt κ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg ha (Real.sqrt_nonneg _), ?_⟩
  rw [div_pow, Real.sq_sqrt hκ.le]
  exact he

variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  (hpos : 0 < value W hd ho hb hc hn 0)

def poissonLift : ScalarL2 W →L[ℝ] space W := inverseLift W hd ho hb hc hn 0 le_rfl hpos
def poisson : ScalarL2 W →L[ℝ] ScalarL2 W := inverse W hd ho hb hc hn 0 le_rfl hpos

theorem poisson_variational (f : ScalarL2 W) (v : space W) :
    energy W (poissonLift W hd ho hb hc hn hpos f).val v.val = inner ℝ f (scalarMap W v.val) := by
  simpa only [poissonLift, zero_mul, sub_zero] using inverseLift_variational W hd ho hb hc hn 0 le_rfl hpos f v

theorem poisson_unique (f : ScalarL2 W) (u : space W)
    (hu : ∀ v : space W, energy W u.val v.val = inner ℝ f (scalarMap W v.val)) :
    u = poissonLift W hd ho hb hc hn hpos f := by
  apply inverseLift_unique W hd ho hb hc hn 0 le_rfl hpos f u
  intro v
  simpa only [zero_mul, sub_zero] using hu v

theorem poisson_scalar (f : ScalarL2 W) :
    scalarMap W (poissonLift W hd ho hb hc hn hpos f).val = poisson W hd ho hb hc hn hpos f := rfl

theorem poisson_norm_le (f : ScalarL2 W) :
    ‖poisson W hd ho hb hc hn hpos f‖ ≤ ‖f‖ / value W hd ho hb hc hn 0 := by
  simpa only [poisson, sub_zero] using inverse_norm_le W hd ho hb hc hn 0 le_rfl hpos f

theorem poisson_energy_le (f : ScalarL2 W) :
    energy W (poissonLift W hd ho hb hc hn hpos f).val (poissonLift W hd ho hb hc hn hpos f).val ≤
      ‖f‖ ^ 2 / value W hd ho hb hc hn 0 := by
  rw [poisson_variational, poisson_scalar]
  calc
    _ ≤ ‖f‖ * ‖poisson W hd ho hb hc hn hpos f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖f‖ / value W hd ho hb hc hn 0) :=
      mul_le_mul_of_nonneg_left (poisson_norm_le W hd ho hb hc hn hpos f) (norm_nonneg _)
    _ = _ := by ring

theorem poisson_energy_sqrt_le (f : ScalarL2 W) :
    Real.sqrt (energy W (poissonLift W hd ho hb hc hn hpos f).val (poissonLift W hd ho hb hc hn hpos f).val) ≤
      ‖f‖ / Real.sqrt (value W hd ho hb hc hn 0) :=
  sqrt_energy_bound (norm_nonneg f) hpos (poisson_energy_le W hd ho hb hc hn hpos f)


theorem poisson_nonnegative (f : ScalarL2 W) (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, 0 ≤ poisson W hd ho hb hc hn hpos f x :=
  inverse_nonnegative W hd ho hb hc hn 0 le_rfl hpos f hf

theorem poisson_order (f g : ScalarL2 W) (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, poisson W hd ho hb hc hn hpos f x ≤ poisson W hd ho hb hc hn hpos g x :=
  inverse_order W hd ho hb hc hn 0 le_rfl hpos f g hfg

include hd ho hb hc hn
omit W hpos in
theorem ordinary_poisson_exists_unique (f : ScalarL2 (OrdinaryNeumann.weight D)) :
    ∃! u : space (OrdinaryNeumann.weight D), ∀ v : space (OrdinaryNeumann.weight D),
      energy (OrdinaryNeumann.weight D) u.val v.val = inner ℝ f (scalarMap (OrdinaryNeumann.weight D) v.val) := by
  let W := OrdinaryNeumann.weight D
  have hp := ordinary_ground_positive hd ho hb hc hn
  exact ⟨poissonLift W hd ho hb hc hn hp f, poisson_variational W hd ho hb hc hn hp f,
    fun u hu => poisson_unique W hd ho hb hc hn hp f u hu⟩

end HotSpots.Dirichlet
