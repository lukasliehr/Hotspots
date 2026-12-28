import HotSpots.Spectrum.Forms.DomainInfiniteDimension
import HotSpots.Spectrum.Forms.FormSpectralClassification
import HotSpots.Sobolev.WeakGradient.ZeroGradient
import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! # The actual constant zero mode of the Neumann form -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter

namespace HotSpots

namespace FiniteMean

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

theorem oneL2_norm_sq : ‖oneL2 μ‖ ^ 2 = μ.real univ := by
  rw [BoundedWeight.l2_norm_sq_integral]
  calc
    _ = ∫ _x, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [oneL2_ae μ] with x hx
      simp only [hx, norm_one, one_pow]
    _ = _ := by simp

theorem oneL2_ne_zero (hμ : μ ≠ 0) : oneL2 μ ≠ 0 := by
  have hp : 0 < μ.real univ := ENNReal.toReal_pos
    (fun h => hμ (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top μ univ)
  intro h
  rw [← oneL2_norm_sq μ, h, norm_zero, zero_pow (by decide)] at hp
  exact (lt_irrefl 0) hp

theorem smul_oneL2_ae (c : ℝ) : c • oneL2 μ =ᵐ[μ] (fun _ : α => c) := by
  filter_upwards [Lp.coeFn_smul c (oneL2 μ), oneL2_ae μ] with x hs h1
  simp only [hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]

theorem ae_constant_iff (f : Lp ℝ 2 μ) (c : ℝ) :
    f =ᵐ[μ] (fun _ : α => c) ↔ f = c • oneL2 μ := by
  constructor
  · intro h
    exact Lp.ext (h.trans (smul_oneL2_ae μ c).symm)
  · rintro rfl
    exact smul_oneL2_ae μ c

end FiniteMean

theorem open_domain_measure_ne_zero {d : ℕ} {K : Set (Space d)}
    (ho : IsOpen K) (hn : K.Nonempty) : volume.restrict K ≠ 0 := by
  intro h
  have hm := congrArg (fun μ : Measure (Space d) => μ univ) h
  exact (ho.measure_pos volume hn).ne' (by simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using hm)

namespace Sobolev

variable {d : ℕ} {K : Set (Space d)}

theorem variational_energy (u v : graph K) :
    Variational.energy (scalarMap K) u v = energy u v := by
  rw [Variational.energy, graph_inner, add_sub_cancel_left]

theorem variational_eigenfunction_iff (μ : ℝ) (u : graph K) :
    Variational.IsEigenfunction (scalarMap K) μ u ↔ IsFormEigenfunction μ u := by
  simp only [Variational.IsEigenfunction, IsFormEigenfunction, variational_energy]

variable [IsFiniteMeasure (volume.restrict K)]

def constantOne (K : Set (Space d)) [IsFiniteMeasure (volume.restrict K)] : graph K :=
  ofHasH1Gradient (hasH1Gradient_const K 1)

theorem constantOne_scalar : scalarMap K (constantOne K) = FiniteMean.oneL2 (volume.restrict K) :=
  Lp.ext ((scalar_ofHasH1Gradient (hasH1Gradient_const K 1)).trans (FiniteMean.oneL2_ae _).symm)

theorem constantOne_gradient : gradientMap K (constantOne K) = 0 :=
  Lp.ext ((gradient_ofHasH1Gradient (hasH1Gradient_const K 1)).trans (Lp.coeFn_zero _ _ _).symm)

theorem constantOne_eigenfunction (ho : IsOpen K) (hn : K.Nonempty) :
    Variational.IsEigenfunction (scalarMap K) 0 (constantOne K) := by
  refine ⟨?_, ?_⟩
  · rw [constantOne_scalar]
    exact FiniteMean.oneL2_ne_zero _ (open_domain_measure_ne_zero ho hn)
  · intro v
    rw [variational_energy, energy, constantOne_gradient, inner_zero_left, zero_mul]

theorem energy_zero_scalar_constant (ho : IsOpen K) (hc : IsPreconnected K) (u : graph K)
    (hu : Variational.energy (scalarMap K) u u = 0) :
    ∃ c : ℝ, scalarMap K u = c • scalarMap K (constantOne K) := by
  rw [variational_energy] at hu
  have hG : gradientMap K u = 0 := inner_self_eq_zero.mp hu
  have hGa : gradientMap K u =ᵐ[volume.restrict K] (fun _ => 0) := by
    rw [hG]
    exact Lp.coeFn_zero _ _ _
  have hweak := (hasH1Gradient u).congr EventuallyEq.rfl hGa
  obtain ⟨c, hc'⟩ := hweak.eq_const_of_zero ho hc
  exact ⟨c, by rw [constantOne_scalar]; exact (FiniteMean.ae_constant_iff _ _ c).mp hc'⟩

theorem zero_eigenfunction_smul_constant (ho : IsOpen K) (hc : IsPreconnected K)
    {u : graph K} (hu : Variational.IsEigenfunction (scalarMap K) 0 u) :
    ∃ c : ℝ, u = c • constantOne K := by
  obtain ⟨c, hc'⟩ := energy_zero_scalar_constant ho hc u (by rw [hu.2, zero_mul])
  exact ⟨c, scalarMap_injective ho (by simpa only [map_smul] using hc')⟩

end Sobolev

namespace WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (w : Weight K) [IsFiniteMeasure (volume.restrict K)]

def constantOne : graph w := ofHasH1Gradient w (hasH1Gradient_const K 1)

theorem constantOne_scalar : scalarMap w (constantOne w) = FiniteMean.oneL2 w.measure :=
  Lp.ext ((scalar_ofHasH1Gradient w (hasH1Gradient_const K 1)).trans (FiniteMean.oneL2_ae _).symm)

theorem constantOne_gradient : gradientMap w (constantOne w) = 0 :=
  Lp.ext ((gradient_ofHasH1Gradient w (hasH1Gradient_const K 1)).trans (Lp.coeFn_zero _ _ _).symm)

theorem constantOne_eigenfunction (ho : IsOpen K) (hn : K.Nonempty) :
    Variational.IsEigenfunction (scalarMap w) 0 (constantOne w) := by
  refine ⟨?_, ?_⟩
  · rw [constantOne_scalar]
    exact FiniteMean.oneL2_ne_zero _ (w.measure_ne_zero (open_domain_measure_ne_zero ho hn))
  · intro v
    rw [variational_energy, energy, constantOne_gradient, inner_zero_left, zero_mul]

theorem energy_zero_scalar_constant (ho : IsOpen K) (hc : IsPreconnected K) (u : graph w)
    (hu : Variational.energy (scalarMap w) u u = 0) :
    ∃ c : ℝ, scalarMap w u = c • scalarMap w (constantOne w) := by
  rw [variational_energy] at hu
  obtain ⟨c, hc'⟩ := (energy_eq_zero_iff_constant w ho hc u).mp hu
  exact ⟨c, by rw [constantOne_scalar]; exact (FiniteMean.ae_constant_iff _ _ c).mp hc'⟩

theorem zero_eigenfunction_smul_constant (ho : IsOpen K) (hc : IsPreconnected K)
    {u : graph w} (hu : Variational.IsEigenfunction (scalarMap w) 0 u) :
    ∃ c : ℝ, u = c • constantOne w := by
  obtain ⟨c, hc'⟩ := energy_zero_scalar_constant w ho hc u (by rw [hu.2, zero_mul])
  exact ⟨c, scalarMap_injective w ho (by simpa only [map_smul] using hc')⟩

end WeightedSobolev
end HotSpots
