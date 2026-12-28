import HotSpots.Sobolev.Interval.IntervalBounds

/-! Bounded point evaluations on the actual Euclidean interval Sobolev graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Interval

open RealLine

def domain (A : ℝ) : Set (Space 1) := coordinate ⁻¹' Ioo 0 A

theorem domain_open (A : ℝ) : IsOpen (domain A) := isOpen_Ioo.preimage coordinate.continuous

def scalar {A : ℝ} (u : Sobolev.graph (domain A)) : ℝ → ℝ :=
  Sobolev.scalarMap (domain A) u ∘ point

def derivative {A : ℝ} (u : Sobolev.graph (domain A)) : ℝ → ℝ :=
  coordinate ∘ Sobolev.gradientMap (domain A) u ∘ point

theorem weak_pair {A : ℝ} (u : Sobolev.graph (domain A)) :
    HasWeakDerivative (Ioo 0 A) (scalar u) (derivative u) := by
  apply weakDerivative_iff_gradient.mpr
  simp only [scalar, derivative, Function.comp_def, point_coordinate]
  exact Sobolev.hasH1Gradient u

theorem norm_scalar {A : ℝ} (u : Sobolev.graph (domain A)) :
    ‖(weak_pair u).1.toLp (scalar u)‖ = ‖Sobolev.scalarMap (domain A) u‖ :=
  norm_pullback (Ioo 0 A) (Sobolev.scalarMap (domain A) u)

theorem norm_derivative {A : ℝ} (u : Sobolev.graph (domain A)) :
    ‖(weak_pair u).2.1.toLp (derivative u)‖ = ‖Sobolev.gradientMap (domain A) u‖ := by
  have hg := (Lp.memLp (Sobolev.gradientMap (domain A) u)).comp_measurePreserving
    (point_restrict (Ioo 0 A))
  exact (norm_coordinate_comp hg).trans (norm_pullback (Ioo 0 A) (Sobolev.gradientMap (domain A) u))

def representative {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A)) : ℝ → ℝ :=
  (exists_ac_representative hA (weak_pair u)).choose

theorem representative_ac {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A)) :
    AbsolutelyContinuousOnInterval (representative hA u) 0 A :=
  (exists_ac_representative hA (weak_pair u)).choose_spec.1

theorem representative_continuous {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A)) :
    ContinuousOn (representative hA u) (Icc 0 A) := by
  simpa only [uIcc_of_le hA.le] using (representative_ac hA u).continuousOn

theorem representative_ae {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A)) :
    representative hA u =ᵐ[volume.restrict (Ioo 0 A)] scalar u :=
  (exists_ac_representative hA (weak_pair u)).choose_spec.2.1

theorem representative_hasDerivAt {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 A), HasDerivAt (representative hA u) (derivative u t) t :=
  (exists_ac_representative hA (weak_pair u)).choose_spec.2.2

theorem representative_eq {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A))
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 A))
    (heq : F =ᵐ[volume.restrict (Ioo 0 A)] scalar u) :
    EqOn (representative hA u) F (Icc 0 A) :=
  continuous_representative_unique hA (representative_continuous hA u) hF
    ((representative_ae hA u).trans heq.symm)

theorem scalar_add_ae {A : ℝ} (u v : Sobolev.graph (domain A)) :
    scalar (u + v) =ᵐ[volume.restrict (Ioo 0 A)] (fun t => scalar u t + scalar v t) := by
  have h := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (Lp.coeFn_add (Sobolev.scalarMap (domain A) u) (Sobolev.scalarMap (domain A) v))
  simpa only [scalar, map_add, Function.comp_def, Pi.add_apply] using h

theorem scalar_smul_ae {A : ℝ} (c : ℝ) (u : Sobolev.graph (domain A)) :
    scalar (c • u) =ᵐ[volume.restrict (Ioo 0 A)] (fun t => c * scalar u t) := by
  have h := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (Lp.coeFn_smul c (Sobolev.scalarMap (domain A) u))
  simpa only [scalar, map_smul, Function.comp_def, Pi.smul_apply, smul_eq_mul] using h

theorem representative_add {A : ℝ} (hA : 0 < A) (u v : Sobolev.graph (domain A))
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    representative hA (u + v) x = representative hA u x + representative hA v x := by
  apply representative_eq hA (u + v)
    ((representative_continuous hA u).add (representative_continuous hA v)) _ hx
  filter_upwards [representative_ae hA u, representative_ae hA v, scalar_add_ae u v] with t hu hv hs
  simp only [Pi.add_apply, hu, hv, hs]

theorem representative_smul {A : ℝ} (hA : 0 < A) (c : ℝ) (u : Sobolev.graph (domain A))
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    representative hA (c • u) x = c * representative hA u x := by
  apply representative_eq hA (c • u) (continuousOn_const.mul (representative_continuous hA u)) _ hx
  filter_upwards [representative_ae hA u, scalar_smul_ae c u] with t hu hs
  simp only [Pi.mul_apply, hu, hs]

theorem representative_norm_le {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A))
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖representative hA u x‖ ≤ ((Real.sqrt A)⁻¹ + Real.sqrt A) * ‖u‖ := by
  have hf := (weak_pair u).1.ae_eq (representative_ae hA u).symm
  have hn : ‖hf.toLp (representative hA u)‖ = ‖(weak_pair u).1.toLp (scalar u)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_congr_ae (representative_ae hA u)]
  have hi := ac_supremum_le hA (representative_ac hA u) hf (weak_pair u).2.1
    ((representative_hasDerivAt hA u).mono fun _ ht => ht.deriv) hx
  rw [hn, norm_scalar, norm_derivative] at hi
  apply hi.trans
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Sobolev.norm_scalarMap_le u) (by positivity))
    (mul_le_mul_of_nonneg_left (Sobolev.norm_gradientMap_le u) (Real.sqrt_nonneg _))

def evaluation {A : ℝ} (hA : 0 < A) (x : ℝ) (hx : x ∈ Icc 0 A) :
    Sobolev.graph (domain A) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => representative hA u x
      map_add' := fun u v => representative_add hA u v hx
      map_smul' := fun c u => representative_smul hA c u hx }
    ((Real.sqrt A)⁻¹ + Real.sqrt A) (fun u => representative_norm_le hA u hx)

@[simp] theorem evaluation_apply {A : ℝ} (hA : 0 < A) (x : ℝ) (hx : x ∈ Icc 0 A)
    (u : Sobolev.graph (domain A)) : evaluation hA x hx u = representative hA u x := rfl

theorem evaluation_of_weak_pair {A : ℝ} (hA : 0 < A)
    {f : Space 1 → ℝ} {G : Space 1 → Space 1} (hf : HasH1Gradient (domain A) f G)
    (hc : ContinuousOn (f ∘ point) (Icc 0 A)) {x : ℝ} (hx : x ∈ Icc 0 A) :
    evaluation hA x hx (Sobolev.ofHasH1Gradient hf) = f (point x) := by
  apply representative_eq hA (Sobolev.ofHasH1Gradient hf) hc _ hx
  exact ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (Sobolev.scalar_ofHasH1Gradient hf)).symm

theorem representative_pointwise_le {A : ℝ} (hA : 0 < A) (u : Sobolev.graph (domain A))
    {x y : ℝ} (hx : x ∈ Icc 0 A) (hy : y ∈ Icc 0 A) :
    ‖representative hA u x - representative hA u y‖ ≤
      Real.sqrt |x - y| * ‖Sobolev.gradientMap (domain A) u‖ := by
  have hi := ac_pointwise_le hA.le (representative_ac hA u) (weak_pair u).2.1
    ((representative_hasDerivAt hA u).mono fun _ ht => ht.deriv) hx hy
  rwa [norm_derivative] at hi

def leftTrace {A : ℝ} (hA : 0 < A) : Sobolev.graph (domain A) →L[ℝ] ℝ :=
  evaluation hA 0 ⟨le_rfl, hA.le⟩

def rightTrace {A : ℝ} (hA : 0 < A) : Sobolev.graph (domain A) →L[ℝ] ℝ :=
  evaluation hA A ⟨hA.le, le_rfl⟩

end HotSpots.Interval
