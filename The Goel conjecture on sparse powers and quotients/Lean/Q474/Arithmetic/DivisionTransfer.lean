import Q474.Arithmetic.EffectiveTorusDivision
import Q474.Arithmetic.SimpleCuts
import Q474.Arithmetic.ListSupport

namespace Q474.Arithmetic.StackField
open MonoidAlgebra Q474.Decision Q474.Decision.FieldCode Q474.Geometry
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
local notation "Λ" => Multiplicative (Fin k → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

def PairClassCut (z : 𝓞 K) (F G : List (K × Polynomial K)) (M : ℕ) : Prop :=
  1 ≤ M ∧ (G ≠ [] → ∀ m ≥ M, evalTermList G m ≠ 0) ∧ NondivisionBound (placeSupport z) F G M

set_option maxHeartbeats 1800000 in
theorem division_transfer (z : 𝓞 K) (y : Fin k → Kˣ) (hi : Function.Injective (basisCharacter y))
    (F G : List (K × Polynomial K)) (hd : (G.map Prod.fst).Nodup)
    (hn : ∀ t ∈ G, t.1 ≠ 0 ∧ t.2 ≠ 0) (P Q : R)
    (hf : ∀ m ≥ 1, evalTermList F m = recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m P)
    (he : ∀ m ≥ 1, evalTermList G m = recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m Q)
    (B : ℕ) (hb : torusEmbed Q ≠ 0 → TorusDivisionCut (fun i => (y i : K))
      (fun i => (y i).ne_zero) z (torusEmbed P) (torusEmbed Q) B) :
    PairClassCut z F G (B+1) := by
  by_cases hG : G = []
  · exact ⟨Nat.succ_pos _,fun h => (h hG).elim, fun _ _ h _ => (h (by rw [hG]; rfl)).elim⟩
  have hQ : Q ≠ 0 := by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil G hG
    obtain ⟨γ,hγ,_⟩ := recovered_bases (basisCharacter y) Q G hd hn 1 he
      (coefficients t.2.coeff (t.2.natDegree + 1),t.1) (List.mem_map.mpr ⟨t,ht,rfl⟩)
    intro h
    simp [h] at hγ
  let := Classical.arbitrary (NormalizedGCDMonoid (Polynomial K))
  have hχ : Function.Injective ((Units.coeHom K).comp (basisCharacter y)) :=
    fun _ _ e => hi (Units.ext e)
  have hi' := torusEmbed_injective (fun i => (y i : K)) (fun i => (y i).ne_zero)
    _ (basisCharacter_value y) hχ
  have h := hb (fun e => hQ (hi' (e.trans (map_zero _).symm)))
  refine ⟨Nat.succ_pos _,fun _ m hm => ?_,fun hneg m _ hx => lt_of_not_ge fun hm => ?_⟩
  · rw [he m ((Nat.succ_pos B).trans_le hm), ← torusEmbed_eval (fun i => (y i : K))
      (fun i => (y i).ne_zero) _ (basisCharacter_value y) m ((Nat.succ_pos B).trans_le hm)]
    exact (h m hm).1
  · have hm' : 1 ≤ m := (Nat.succ_pos B).trans_le hm
    rw [hf m hm',he m hm', ← torusEmbed_eval (fun i => (y i : K))
      (fun i => (y i).ne_zero) _ (basisCharacter_value y) m hm',
      ← torusEmbed_eval (fun i => (y i : K))
      (fun i => (y i).ne_zero) _ (basisCharacter_value y) m hm'] at hx
    obtain ⟨c,hc,hc'⟩ := (h m hm).2 hx
    obtain ⟨b,hb',hdvd⟩ := clear_torus_multiplier (fun i => (y i : K))
      (fun i => (y i).ne_zero) _ (basisCharacter_value y) hχ P Q c hc hc'
    obtain ⟨H,hH⟩ := replace_scalar_content hQ hb' hdvd
    exact hneg (content_to_multiplier (basisCharacter y) hG hd hn hf he H hH)

end
end Q474.Arithmetic.StackField

