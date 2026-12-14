import Q476.GeomGenericFractions

/-! Polynomial relations at a generic point specialize to a point
at which all chosen denominators remain nonzero. -/

namespace Q476.GeomPointedRelations

open GeomGenericFractions MvPolynomial

variable {L E M ι τ : Type*} [Field L] [Field E] [Field M] [Algebra L E] [Algebra L M]

theorem specialize (x : ι → E) (u : ι → M)
    (source : ∀ p : MvPolynomial ι L, aeval x p = 0 → aeval u p = 0)
    (y : τ → E) (v : τ → M)
    (rep : ∀ i, Represents (L := L) x u (y i) (v i)) (p : MvPolynomial τ L)
    (h : aeval y p = 0) : aeval v p = 0 := by
  have hp : Represents (L := L) x u (aeval y p) (aeval v p) := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨C a,1,by simp,by simp,by simp⟩
    | add a b ha hb =>
      rw [map_add, map_add]
      exact ha.add hb
    | mul_X a i ha =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      exact ha.mul (rep i)
  obtain ⟨a,b,hb,ha,hu⟩ := hp
  rw [h,mul_zero] at ha
  exact (mul_eq_zero.mp (hu.symm.trans (source a ha))).resolve_left hb

theorem graph_specialize {d : ℕ} (x : Fin d → E) (u : Fin d → M)
    (source : ∀ p : MvPolynomial (Fin d) L, aeval x p = 0 → aeval u p = 0)
    (P : Fin d → MvPolynomial (Fin d) L) (j : Fin d) (unit : aeval u (P j) ≠ 0)
    (y : Fin d → E) (v : Fin d → M)
    (hy : ∀ i, aeval x (P i) = aeval x (P j) * y i)
    (hv : ∀ i, aeval u (P i) = aeval u (P j) * v i) :
    ∀ p : MvPolynomial (Fin d ⊕ Fin d) L,
      aeval (Sum.elim x y) p = 0 → aeval (Sum.elim u v) p = 0 := by
  apply specialize x u source
  rintro (i|i)
  · exact ⟨X i,1,by simp,by simp,by simp⟩
  · exact ⟨P i,P j,unit,hy i,hv i⟩

/-- The same clearing of denominators works on all points simultaneously.
Each denominator in the induction is nonzero throughout this chart. -/
theorem graph_generic {d : ℕ} {Z : Type*}
    (x y : Fin d → E) (u v : Z → Fin d → L)
    (source : ∀ p : MvPolynomial (Fin d) L, aeval x p = 0 ↔ ∀ z, eval (u z) p = 0)
    (P : Fin d → MvPolynomial (Fin d) L) (j : Fin d)
    (unit : aeval x (P j) ≠ 0) (hne : ∀ z, eval (u z) (P j) ≠ 0)
    (hy : ∀ i, aeval x (P i) = aeval x (P j) * y i)
    (hv : ∀ z i, eval (u z) (P i) = eval (u z) (P j) * v z i) :
    ∀ p : MvPolynomial (Fin d ⊕ Fin d) L,
      aeval (Sum.elim x y) p = 0 ↔ ∀ z, eval (Sum.elim (u z) (v z)) p = 0 := by
  let rep (p : MvPolynomial (Fin d ⊕ Fin d) L) :=
    ∃ a b : MvPolynomial (Fin d) L,
      aeval x b ≠ 0 ∧ aeval x a = aeval x b * aeval (Sum.elim x y) p ∧
      ∀ z, eval (u z) b ≠ 0 ∧
        eval (u z) a = eval (u z) b * eval (Sum.elim (u z) (v z)) p
  have vars (i : Fin d ⊕ Fin d) : rep (X i) := by
    rcases i with i|i
    · exact ⟨X i,1,by simp,by simp,fun z => by simp⟩
    · exact ⟨P i,P j,unit,by simpa using hy i, fun z => ⟨hne z,by simpa using hv z i⟩⟩
  have represents (p : MvPolynomial (Fin d ⊕ Fin d) L) : rep p := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨C a,1,by simp,by simp,fun _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨a,b,hb,ha,h⟩ := hp
      obtain ⟨c,r,hr,hc,g⟩ := hq
      refine ⟨a*r+b*c,b*r,by rw [map_mul]; exact mul_ne_zero hb hr,?_,?_⟩
      · simp only [map_add,map_mul,ha,hc]
        ring
      intro z
      refine ⟨by rw [map_mul]; exact mul_ne_zero (h z).1 (g z).1,?_⟩
      simp only [map_add,map_mul,(h z).2,(g z).2]
      ring
    | mul_X p i hp =>
      obtain ⟨a,b,hb,ha,h⟩ := hp
      obtain ⟨c,r,hr,hc,g⟩ := vars i
      refine ⟨a*c,b*r,by rw [map_mul]; exact mul_ne_zero hb hr,?_,?_⟩
      · simp only [map_mul,ha,hc]
        ring
      intro z
      refine ⟨by rw [map_mul]; exact mul_ne_zero (h z).1 (g z).1,?_⟩
      simp only [map_mul,(h z).2,(g z).2]
      ring
  intro p
  obtain ⟨a,b,hb,ha,h⟩ := represents p
  constructor
  · intro hp z
    have hz := (source a).mp (by rw [ha,hp,mul_zero]) z
    rw [(h z).2] at hz
    exact (mul_eq_zero.mp hz).resolve_left (h z).1
  · intro hp
    have hz := (source a).mpr (fun z => by rw [(h z).2,hp z,mul_zero])
    rw [ha] at hz
    exact (mul_eq_zero.mp hz).resolve_left hb

end Q476.GeomPointedRelations
