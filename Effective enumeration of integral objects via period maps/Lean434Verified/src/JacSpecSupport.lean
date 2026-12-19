import JacSpecialize
import PatchTestCorrect
import JacRadical

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective Q478.External MvPolynomial

namespace Bridge434.Jac

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {k Ω : Type} [Field k] [NumberField k] [Field Ω] [CharZero Ω]
  [Algebra k Ω] {X : Scheme.{0}} {π : X ⟶ Sp k}

noncomputable def specSupport (P : Patch π) (c : Coeff) (q : EqPatch) (α : k) :
    Ideal (MvPolynomial (Fin P.n) k) :=
  Ideal.map (specAt α P.n)
    (Ideal.span {p | p ∈ (expandCoeff c :: q.2.map (expandPoly P.n)).map
      (decodePoly decodeRat (P.n + 1))})

private theorem eval_spec {n : ℕ} (α : k) (z : Fin n → Ω)
    (p : MvPolynomial (Fin (n + 1)) ℚ) :
    aeval z (specAt α n p) = aeval (Fin.cons (algebraMap k Ω α) z) p := by
  have h : ((aeval z : MvPolynomial (Fin n) k →ₐ[k] Ω).restrictScalars ℚ).comp
      (specAt α n) = aeval (Fin.cons (algebraMap k Ω α) z) := by
    apply MvPolynomial.algHom_ext
    intro i
    change aeval z (specAt α n (MvPolynomial.X i)) = _
    cases i using Fin.cases <;> simp
  exact DFunLike.congr_fun h p

theorem specSupport_iff {P : Patch π} {c : Coeff} {q : EqPatch} {α : k}
    (hc : c.Represents α) (hq : q.Encodes α P) (z : Fin P.n → Ω) :
    z ∈ zeroLocus Ω (specSupport P c q α) ↔
      ∃ x : X.pt Ω, π.pt x = Sp.pt (algebraMap k Ω) ∧ x.support ∈ P.U ∧ P.ev x = z := by
  change specSupport P c q α ≤ RingHom.ker (aeval z) ↔ _
  rw [specSupport, Ideal.map_le_iff_le_comap, Ideal.span_le]
  constructor
  · intro hz
    have hs : q.Holds (algebraMap k Ω α) (List.ofFn z) := by
      refine ⟨by simpa only [List.length_ofFn] using hq.1.symm, ?_⟩
      intro p hp
      have he : aeval z (specAt α P.n (decodePoly decodeRat (P.n+1) (expandPoly P.n p))) = 0 :=
        hz (List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩)
      rw [eval_spec, expandPoly_eval, Fin.cons_zero] at he
      simpa only [Fin.cons_succ] using he
    obtain ⟨x, hx, hu, he⟩ := (hq.2 _).mp hs
    exact ⟨x, hx, hu, List.ofFn_injective he⟩
  · rintro ⟨x, hx, hu, rfl⟩ p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    change aeval (P.ev x) (specAt α P.n (decodePoly decodeRat (P.n+1) t)) = 0
    rw [eval_spec]
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [expandCoeff_eval, Fin.cons_zero]
      exact hc.eval_map (algebraMap k Ω)
    · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ht
      rw [expandPoly_eval, Fin.cons_zero]
      simpa only [Fin.cons_succ, Patch.coord] using
        ((hq.2 (P.coord x)).mpr ⟨x, hx, hu, rfl⟩).2 u hu'

end Bridge434.Jac
