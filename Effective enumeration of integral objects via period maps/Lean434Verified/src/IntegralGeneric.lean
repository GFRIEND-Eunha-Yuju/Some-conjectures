import IntegralFraction
import IntegralOverlap
import IntegralFill

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434

universe u
set_option maxHeartbeats 1600000

variable {R K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {A B V W : Scheme.{u}} (a : A ⟶ Sp R) (b : B ⟶ Sp R) [Smooth a] [Smooth b]
    {i : V ⟶ W} [IsIntegralHom i]

theorem extend_overlap
    (g : pullback (Sp.map (algebraMap R K)) (pullback.fst a b ≫ a) ⟶ V)
    (t : pullback a b ⟶ W)
    (h : g ≫ i = pullback.snd (Sp.map (algebraMap R K)) (pullback.fst a b ≫ a) ≫ t) :
    ∃! l : pullback a b ⟶ V,
      pullback.snd (Sp.map (algebraMap R K)) (pullback.fst a b ≫ a) ≫ l = g ∧ l ≫ i = t :=
  integral_fill (overlap_llp (fraction_llp R K) a b) g t h

theorem triple_eq {C : Scheme.{u}} (c : C ⟶ Sp R) [Smooth c]
    {g h : pullback (pullback.fst a b ≫ a) c ⟶ V} (hi : g ≫ i = h ≫ i)
    (he : pullback.snd (Sp.map (algebraMap R K))
      (pullback.fst (pullback.fst a b ≫ a) c ≫ (pullback.fst a b ≫ a)) ≫ g =
      pullback.snd (Sp.map (algebraMap R K))
      (pullback.fst (pullback.fst a b ≫ a) c ≫ (pullback.fst a b ≫ a)) ≫ h) :
    g = h :=
  integral_unique (triple_overlap_llp (fraction_llp R K) a b c) he hi

#print axioms extend_overlap
#print axioms triple_eq
end Bridge434
