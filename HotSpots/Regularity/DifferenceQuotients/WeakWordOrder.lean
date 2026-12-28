import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrayOrders

/-! An equivalent finite-order description by actual iterated weak words.
Uniqueness makes independently chosen word derivatives into one closed array. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

def HasWord (D : Set (Space d)) (f : WeakPartial.Scalar D) :
    List (Fin d) → WeakPartial.Scalar D → Prop
  | [], g => g = f
  | a :: w, g => ∃ p : WeakPartial.Scalar D, HasWord D f w p ∧
      HasWeakPartial D (EuclideanSpace.single a 1) p g

def HasOrder (D : Set (Space d)) (m : ℕ) (f : WeakPartial.Scalar D) : Prop :=
  ∀ w : List (Fin d), w.length ≤ m → ∃ g : WeakPartial.Scalar D, HasWord D f w g

theorem hasWord_unique (ho : IsOpen D) {f g G : WeakPartial.Scalar D} {w : List (Fin d)}
    (hg : HasWord D f w g) (hG : HasWord D f w G) : g = G := by
  induction w generalizing g G with
  | nil => exact hg.trans hG.symm
  | cons a w ih =>
    obtain ⟨p, hp, hg⟩ := hg
    obtain ⟨q, hq, hG⟩ := hG
    have he := ih hp hq
    subst q
    exact Lp.ext (hg.unique hG ho)

theorem hasWord_append {f g : WeakPartial.Scalar D} (w z : List (Fin d)) :
    HasWord D f (w ++ z) g ↔ ∃ p : WeakPartial.Scalar D, HasWord D f z p ∧ HasWord D p w g := by
  induction w generalizing g with
  | nil => simp [HasWord]
  | cons a w ih =>
    constructor
    · rintro ⟨p, hp, hg⟩
      obtain ⟨q, hq, hp⟩ := ih.mp hp
      exact ⟨q, hq, p, hp, hg⟩
    · rintro ⟨q, hq, p, hp, hg⟩
      exact ⟨p, ih.mpr ⟨q, hq, hp⟩, hg⟩

theorem hasOrder_mono {f : WeakPartial.Scalar D} {k : ℕ} (hf : HasOrder D m f) (hkm : k ≤ m) :
    HasOrder D k f := fun w hw => hf w (hw.trans hkm)

theorem component_hasWord (u : graph D m) (w : Word d m) :
    HasWord D (scalarMap D m u) (List.ofFn w.2) (u.val w) := by
  obtain ⟨⟨k, hk⟩, w⟩ := w
  induction k with
  | zero =>
    have hw : (⟨⟨0, hk⟩, w⟩ : Word d m) = root d m := by
      congr 1
      funext i
      exact Fin.elim0 i
    rw [hw]
    rfl
  | succ k ih =>
    let p : Word d m := ⟨⟨k, by omega⟩, Fin.tail w⟩
    have hp : p.1.val < m := by dsimp [p]; omega
    have he : prepend (w 0) p hp = (⟨⟨k + 1, hk⟩, w⟩ : Word d m) := by
      simp only [prepend, p, Fin.cons_self_tail]
    rw [List.ofFn_succ]
    refine ⟨u.val p, ?_, ?_⟩
    · exact ih _ _
    · simpa only [he] using weakPartial u p hp (w 0)

theorem hasOrder_scalar (u : graph D m) : HasOrder D m (scalarMap D m u) := by
  intro w hw
  let z : Word d m := ⟨⟨w.length, by omega⟩, w.get⟩
  refine ⟨u.val z, ?_⟩
  simpa only [z, List.ofFn_get] using component_hasWord u z

theorem hasOrder_iff_array (ho : IsOpen D) (f : WeakPartial.Scalar D) :
    HasOrder D m f ↔ ∃ u : graph D m, scalarMap D m u = f := by
  classical
  constructor
  · intro hf
    have hex (w : Word d m) : ∃ g : WeakPartial.Scalar D, HasWord D f (List.ofFn w.2) g :=
      hf _ (by simp only [List.length_ofFn]; exact Nat.le_of_lt_succ w.1.isLt)
    choose g hg using hex
    have hroot : g (root d m) = f := hg (root d m)
    have hgraph : WithLp.toLp 2 g ∈ graph D m := by
      apply (mem_graph_iff _).mpr
      intro w hw a
      change HasWeakPartial D (EuclideanSpace.single a 1) (g w) (g (prepend a w hw))
      have hc := hg (prepend a w hw)
      change HasWord D f (List.ofFn (Fin.cons a w.2)) (g (prepend a w hw)) at hc
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] at hc
      obtain ⟨p, hp, hc⟩ := hc
      have he : p = g w := hasWord_unique ho hp (hg w)
      rwa [he] at hc
    exact ⟨⟨WithLp.toLp 2 g, hgraph⟩, hroot⟩
  · rintro ⟨u, rfl⟩
    exact hasOrder_scalar u

end HotSpots.WeakArray
