import ZeroJoinValue

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech MvPolynomial
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} {U A B K M : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Field K] [Field M] [Algebra K M]
  {d w k n m : ℕ} (T : Chart D U A B d w k)
  {x : Spec (CommRingCat.of M) ⟶ D.U} (e : Fin n ≃ (M ≃ₐ[K] M))
  (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})

def Chart.rows (a : Fin m) := coord T.r (r a).val ∘ T.P.val

theorem Chart.source_iff {q : Fin k → MvPolynomial (Fin d) U} (hq : T.SourceRep q)
    (i : Fin n) (a : Fin m) :
    arrowSource e r i a ↔ ∀ j, eval₂ (coord T.u x) (T.rows r a) (q j) =
      e i (coord T.u x (T.l j)) := by
  have hv := T.source_value hq (r a).val
  rw [(r a).property] at hv
  unfold arrowSource
  rw [← (coord_inj T.u).eq_iff, coord_pre]
  constructor
  · intro h j
    rw [← show coord T.u ((r a).val ≫ D.s) (T.l j) = eval₂ (coord T.u x) (T.rows r a) (q j)
      from hv j, h]
    rfl
  · intro h
    apply T.source_ext
    intro j
    exact (hv j).trans (h j)

theorem Chart.join_iff {p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U} (hp : T.JoinRep p)
    (i : Fin n) (a b c : Fin m) :
    arrowJoin e r i a b c ↔ arrowSource e r i a ∧ ∀ j, T.rows r c j =
      eval₂ (coord T.u x) (Sum.elim (⇑(e i) ∘ T.rows r b) (T.rows r a)) (p j) := by
  let z := Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ (r b).val
  have hz : z ≫ D.t = Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ x := by
    unfold z
    rw [Category.assoc, (r b).property]
  have hv (h : z ≫ D.t = (r a).val ≫ D.s) (j : Fin d) :
      coord T.r (D.join z (r a).val h) (T.P.val j) =
        eval₂ (coord T.u x) (Sum.elim (⇑(e i) ∘ T.rows r b) (T.rows r a)) (p j) := by
    rw [T.join_value hp, (r a).property]
    unfold z
    rw [coord_pre]
    rfl
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h.symm.trans hz, fun j => ?_⟩
    change coord T.r (r c).val (T.P.val j) = _
    rw [he]
    exact hv h j
  · rintro ⟨hs, he⟩
    have h := hz.trans hs.symm
    refine ⟨h, T.arrow_ext ?_ ?_⟩
    · rw [(r c).property, Atlas.join_t, (r a).property]
    · exact fun j => (he j).trans (hv h j).symm

#print axioms Chart.source_iff
#print axioms Chart.join_iff
end
end ZeroJoin

