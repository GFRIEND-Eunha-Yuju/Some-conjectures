import Q476.GeomActiveChart
import Q476.GeomGenericConeDegree
import Q476.GeomPointedRelations
import Q476.GeomSecondBounds

/-! Restricting source and image coordinates to a dense open trace of a curve. -/

namespace Q476.GeomActiveRelations

open Algo MvPolynomial
open scoped Q476.Algo.Zariski Pointwise

variable {L M : Type*} [Field L] [Field M] [Algebra L M] {d : ℕ}

theorem last {Y : Type*} {S D : Set Y} {f : Y → Y} (n : ℕ)
    (x : Y) (hx : x ∈ iteratedDomain S D f n) : f^[n] x ∈ S := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [iteratedDomain] at hx
    exact ih (f x) hx.2

theorem dense (C : Set (NormalPoint L d)) (irr : IsPreirreducible C)
    (U : Set (NormalPoint L d)) (ho : IsOpen U) (hn : (C ∩ U).Nonempty)
    (Z : Set (NormalPoint L d)) (inside : Z ⊆ C) (sub : C ∩ U ⊆ Z) :
    DenseRange (Set.inclusion sub) := by
  have h := GeomActiveChart.trace_dense_on C irr U ho hn Z inside sub
  have incl : (Subtype.val : Z → NormalPoint L d) ⁻¹' U ⊆ Set.range (Set.inclusion sub) :=
    fun z hz => ⟨⟨z.val,inside z.property,hz⟩,rfl⟩
  exact fun z => closure_mono incl (h z)

theorem restricted (C : Set (NormalPoint L d)) (irr : IsPreirreducible C)
    (U : Set (NormalPoint L d)) (ho : IsOpen U) (hn : (C ∩ U).Nonempty)
    (i : Fin d) (unit : ∀ z ∈ C ∩ U, z.val i = 1)
    (u : Fin d → M) (source : ∀ p : MvPolynomial (Fin d) L, aeval u p = 0 ↔
      ∀ z ∈ C, z.val i = 1 → eval z.val p = 0) :
    ∀ p : MvPolynomial (Fin d) L, aeval u p = 0 ↔ ∀ z : ↥(C ∩ U), eval z.val.val p = 0 := by
  intro p
  rw [source p]
  refine ⟨fun h z => h z.val z.property.1 (unit _ z.property), ?_⟩
  intro h z hz hu
  obtain ⟨m,q,hq,eq⟩ := GeomGenericSource.unit_form i p
  have sub : C ∩ U ⊆ {w : NormalPoint L d | eval w.val q = 0} :=
    fun w hw => (eq _ (unit w hw)).trans (h ⟨w,hw⟩)
  rw [← eq _ hu]
  exact closure_minimal sub (isClosed_homogeneous_zero hq)
    (subset_closure_inter_of_isPreirreducible_of_isOpen irr ho hn hz)

theorem graph (X : Set (NormalPoint L d)) (hn : X.Nonempty)
    (y : NormalPoint L d → NormalPoint L d) (j : Fin d)
    (unit : ∀ z ∈ X, (y z).val j = 1)
    (P : Fin d → MvPolynomial (Fin d) L)
    (rep : ∀ z ∈ X, ∃ t : L, t ≠ 0 ∧
      (y z).val = t • (fun l => eval z.val (P l)))
    (u : Fin d → M) (source : ∀ p : MvPolynomial (Fin d) L, aeval u p = 0 ↔
      ∀ z : X, eval z.val.val p = 0) :
    ∃ v : Fin d → M, v j = 1 ∧ aeval u (P j) ≠ 0 ∧
      (∀ l, aeval u (P l) = aeval u (P j) * v l) ∧
      ∀ p : MvPolynomial (Fin d ⊕ Fin d) L,
        aeval (Sum.elim u v) p = 0 ↔ ∀ z : X,
          eval (Sum.elim z.val.val (y z.val).val) p = 0 := by
  have point (z : X) : eval z.val.val (P j) ≠ 0 ∧
      ∀ l, eval z.val.val (P l) = eval z.val.val (P j) * (y z.val).val l := by
    obtain ⟨t, _, he⟩ := rep z.val z.property
    have e := unit z.val z.property
    rw [he, Pi.smul_apply, smul_eq_mul] at e
    change t * eval z.val.val (P j) = 1 at e
    refine ⟨fun h => zero_ne_one (by simpa only [h, mul_zero] using e), ?_⟩
    intro l
    rw [he, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ t, e, one_mul]
  have den : aeval u (P j) ≠ 0 := by
    obtain ⟨z,hz⟩ := hn
    exact fun h => (point ⟨z,hz⟩).1 ((source _).mp h ⟨z,hz⟩)
  let v := fun l => aeval u (P l) / aeval u (P j)
  have hv (l) : aeval u (P l) = aeval u (P j) * v l := (mul_div_cancel₀ _ den).symm
  exact ⟨v, div_self den, den, hv, GeomPointedRelations.graph_generic u v
    (fun z : X => z.val.val) (fun z => (y z.val).val) source P j den
    (fun z => (point z).1) hv (fun z => (point z).2)⟩

theorem target (X : Set (NormalPoint L d)) (y : NormalPoint L d → NormalPoint L d)
    (u v : Fin d → M)
    (rel : ∀ p : MvPolynomial (Fin d ⊕ Fin d) L,
        aeval (Sum.elim u v) p = 0 ↔ ∀ z : X,
          eval (Sum.elim z.val.val (y z.val).val) p = 0)
    (p : MvPolynomial (Fin d) L) (h : ∀ z ∈ X, eval (y z).val p = 0) :
    aeval v p = 0 := by
  have e : aeval (Sum.elim u v) (rename Sum.inr p) = aeval v p := by
    rw [aeval_rename]
    rfl
  rw [← e, rel]
  intro z
  rw [eval_rename]
  exact h z.val z.property

end Q476.GeomActiveRelations
