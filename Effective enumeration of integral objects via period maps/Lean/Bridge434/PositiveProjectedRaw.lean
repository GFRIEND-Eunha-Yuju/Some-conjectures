import PositiveProjectedOpen
import OAI.NumberTheory.Transcendence.Geo.Point.Local

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {F B : Type} [Field F] [CommRing B] {X : Scheme.{0}}
  (π : X ⟶ Sp F) [LocallyOfFiniteType π] (W : X.Opens) (hw : IsCompact (W : Set X))
  {k r n : ℕ} (a : Fin k → X.Raw) (b : Fin r → X.Raw)
  (ha : ∀ i, X.RegOn W (a i)) (hb : ∀ i, X.RegOn W (b i))

include hw ha hb in
theorem projected_raw :
    ∃ P : Projected F (Fin k ⊕ Fin r), ∀ x y,
      P.Holds (RingHom.id F) (Sum.elim x y) ↔
      ∃ z : X.pt F, π.pt z = Sp.pt (RingHom.id F) ∧ z.support ∈ W ∧
        (∀ i, z.eval (a i) = x i) ∧ ∀ j, z.eval (b j) = y j := by
  obtain ⟨P,hP⟩ := projected_open π W hw (Sum.elim a b)
    (by rintro (i | j); exact ha i; exact hb j)
  refine ⟨P, fun x y => (hP _).trans ?_⟩
  constructor
  · rintro ⟨z,hz,hu,h⟩
    exact ⟨z,hz,hu,fun i => h (.inl i),fun j => h (.inr j)⟩
  · rintro ⟨z,hz,hu,hx,hy⟩
    refine ⟨z,hz,hu,?_⟩
    rintro (i | j)
    · exact hx i
    · exact hy j

include hw ha hb in
theorem projected_raw_witness (f : X ⟶ Sp B) (v : Bool → Fin n → B) :
    ∃ H : Projected F (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n), ∀ x y u w,
      H.Holds (RingHom.id F) (Sum.elim x (Sum.elim y (Sum.elim u w))) ↔
      ∃ z : X.pt F, π.pt z = Sp.pt (RingHom.id F) ∧ z.support ∈ W ∧
        (∀ i, z.eval (a i) = x i) ∧ (∀ j, z.eval (b j) = y j) ∧
        (∀ j, (f.pt z).toRingHom (v true j) = u j) ∧
        ∀ j, (f.pt z).toRingHom (v false j) = w j := by
  let t := fun s j => f.spCoord (v s j)
  have ht (s : Bool) (j : Fin n) : X.RegOn W (t s j) :=
    fun x _ => f.regAt_spCoord _ x
  obtain ⟨H,hH⟩ := projected_open π W hw
    (Sum.elim a (Sum.elim b (Sum.elim (t true) (t false))))
    (by
      rintro (i | j | l | l)
      · exact ha i
      · exact hb j
      · exact ht true l
      · exact ht false l)
  refine ⟨H, fun x y u w => (hH _).trans ?_⟩
  constructor
  · rintro ⟨z,hz,hu,h⟩
    refine ⟨z,hz,hu,fun i => h (.inl i),fun j => h (.inr (.inl j)),?_,?_⟩
    · intro j
      rw [← f.eval_spCoord]
      exact h (.inr (.inr (.inl j)))
    · intro j
      rw [← f.eval_spCoord]
      exact h (.inr (.inr (.inr j)))
  · rintro ⟨z,hz,hu,hx,hy,hu',hw'⟩
    refine ⟨z,hz,hu,?_⟩
    rintro (i | j | l | l)
    · exact hx i
    · exact hy j
    · exact (f.eval_spCoord _ z).trans (hu' l)
    · exact (f.eval_spCoord _ z).trans (hw' l)

end Positive
