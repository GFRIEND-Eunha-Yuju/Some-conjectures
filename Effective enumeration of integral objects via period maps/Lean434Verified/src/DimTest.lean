import PatchTestCorrect

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

theorem patchTest_extra {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch} {α : K} {c : Coeff}
    (hc : c.Represents α) (hq : q.Encodes α P) (ps : List Poly) :
    patchTest c (q.1, q.2 ++ ps) = true ↔
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (y : X.pt F),
        π.pt y = Sp.pt (algebraMap K F) ∧ y.support ∈ P.U ∧
        ∀ p ∈ ps, p.eval (algebraMap K F α) (P.coord y) = 0 := by
  change hasPoint478 (q.1 + 1, expandCoeff c :: (q.2 ++ ps).map (expandPoly q.1)) =
    true ↔ _
  constructor
  · intro ht
    obtain ⟨x, hx⟩ := (hasPoint478_correct _ (AlgebraicClosure ℚ)).mp ht
    have hroot := hx (expandCoeff c) List.mem_cons_self
    rw [expandCoeff_eval] at hroot
    obtain ⟨f, hf⟩ := patch_root hc hroot
    letI := f.toAlgebra
    have hall : ∀ p ∈ q.2 ++ ps, p.eval (algebraMap K (AlgebraicClosure ℚ) α)
        (List.ofFn (fun i : Fin q.1 => x i.succ)) = 0 := by
      intro p hp
      have he := hx (expandPoly q.1 p)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [expandPoly_eval] at he
      rw [show algebraMap K (AlgebraicClosure ℚ) α = x 0 from hf]
      exact he
    have hs : q.Holds (algebraMap K (AlgebraicClosure ℚ) α)
        (List.ofFn (fun i : Fin q.1 => x i.succ)) :=
      ⟨List.length_ofFn, fun p hp => hall p (List.mem_append.mpr (.inl hp))⟩
    obtain ⟨y, hy, hm, he⟩ := (hq.2 _).mp hs
    refine ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, y, hy, hm, ?_⟩
    intro p hp
    rw [he]
    exact hall p (List.mem_append.mpr (.inr hp))
  · rintro ⟨F, inst, alg, y, hy, hm, hp⟩
    letI : Field F := inst
    letI : Algebra K F := alg
    letI : CharZero F := ⟨fun m n e => Nat.cast_injective (R := K)
      ((algebraMap K F).injective (by simpa using e))⟩
    have hs := (hq.2 (P.coord y)).mpr ⟨y, hy, hm, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Fin q.1 → F, List.ofFn u = P.coord y := by
      rw [← hs.1]
      exact ⟨_, List.ofFn_get _⟩
    refine test_of_solution _ (Fin.cons (algebraMap K F α) u) ?_
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · rw [expandCoeff_eval, Fin.cons_zero]
      exact hc.eval_map (algebraMap K F)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      rw [expandPoly_eval, Fin.cons_zero]
      have he := (List.mem_append.mp ht).elim (hs.2 t) (hp t)
      simpa only [Fin.cons_succ, hu] using he

#print axioms patchTest_extra

end Q478.External
