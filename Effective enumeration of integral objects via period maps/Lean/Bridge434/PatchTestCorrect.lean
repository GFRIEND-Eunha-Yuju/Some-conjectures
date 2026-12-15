import PatchEval
import PatchPoint
import PatchRoot

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective
open MvPolynomial

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

theorem test_of_solution (s : System478) {F : Type} [Field F] [Algebra ℚ F]
    (x : Fin s.1 → F) (hx : ∀ p ∈ s.2, aeval x (decodePoly decodeRat s.1 p) = 0) :
    hasPoint478 s = true := by
  have one : decodePoly decodeRat s.1 [([], (1,1))] = 1 := by
    simp [decodePoly, decodeRat]
  unfold hasPoint478 test478
  simp only [one, Bool.not_eq_true', decide_eq_false_iff_not]
  intro h
  have hi : Ideal.span {p | p ∈ s.2.map (decodePoly decodeRat s.1)} ≤
      RingHom.ker (aeval x).toRingHom := by
    refine Ideal.span_le.mpr ?_
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact RingHom.mem_ker.mpr (hx t ht)
  have he : aeval x (1 : MvPolynomial (Fin s.1) ℚ) = 0 := RingHom.mem_ker.mp (hi h)
  simpa using he

theorem patchTest_correct {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch} {α : K} {c : Coeff}
    (hc : c.Represents α) (hq : q.Encodes α P) :
    patchTest c q = true ↔ (P.U : Set X).Nonempty := by
  unfold patchTest
  constructor
  · intro ht
    obtain ⟨x, hx⟩ := (hasPoint478_correct _ (AlgebraicClosure ℚ)).mp ht
    have hroot := hx (expandCoeff c) List.mem_cons_self
    rw [expandCoeff_eval] at hroot
    obtain ⟨f, hf⟩ := patch_root hc hroot
    letI := f.toAlgebra
    have hs : q.Holds (algebraMap K (AlgebraicClosure ℚ) α)
        (List.ofFn (fun i : Fin q.1 => x i.succ)) := by
      refine ⟨List.length_ofFn, ?_⟩
      intro p hp
      have he := hx (expandPoly q.1 p)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [expandPoly_eval] at he
      rw [show algebraMap K (AlgebraicClosure ℚ) α = x 0 from hf]
      exact he
    obtain ⟨y, _, hy, _⟩ := (hq.2 _).mp hs
    exact ⟨y.support, hy⟩
  · intro h
    obtain ⟨F, inst, alg, y, hy, hm⟩ := patch_point P h
    letI : Field F := inst
    letI : Algebra K F := alg
    letI : CharZero F := ⟨fun m n e => Nat.cast_injective (R := K)
      ((algebraMap K F).injective (by simpa using e))⟩
    have hs := (hq.2 (P.coord y)).mpr ⟨y, hy, hm, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Fin q.1 → F, List.ofFn u = P.coord y := by
      rw [← hs.1]
      exact ⟨_, List.ofFn_get _⟩
    refine test_of_solution _ (Fin.cons (algebraMap K F α) u) ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [expandCoeff_eval, Fin.cons_zero]
      exact hc.eval_map (algebraMap K F)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      rw [expandPoly_eval, Fin.cons_zero]
      simpa only [Fin.cons_succ, hu] using hs.2 t ht

#print axioms patchTest_correct

end Q478.External
