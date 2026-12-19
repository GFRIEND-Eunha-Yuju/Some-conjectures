import PositiveGaloisTest
import OAI.NumberTheory.Transcendence.Eff.Galois

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open scoped Classical

private theorem match_coefficients {k : ℕ} (l : List (Fin k →₀ ℕ))
    (σ : GQ) (f g : Eqns k)
    (hf : ∀ p ∈ f, ∀ m ∈ p.support, m ∈ l)
    (hg : ∀ p ∈ g, ∀ m ∈ p.support, m ∈ l)
    (hlen : g.length = f.length) :
    (f.flatMap fun p => l.map fun m => p.coeff m).map σ =
      (g.flatMap fun p => l.map fun m => p.coeff m) ↔
      g = f.map (MvPolynomial.map σ.toRingHom) := by
  induction f generalizing g with
  | nil => simp at hlen; subst g; simp
  | cons p f ih =>
    cases g with
    | nil => simp at hlen
    | cons q g =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.cons.injEq]
      have tail := ih g (fun r hr => hf r (List.mem_cons_of_mem _ hr))
        (fun r hr => hg r (List.mem_cons_of_mem _ hr)) hlen
      constructor
      · intro h
        have take_prefix (u v : List qbar) (hu : u.length = l.length) :
            (u ++ v).take l.length = u := by
          rw [← hu, List.take_left]
        have e : ((l.map fun m => p.coeff m).map σ) = (l.map fun m => q.coeff m) := by
          have head := congrArg (List.take l.length) h
          rw [take_prefix _ _ (by simp), take_prefix _ _ (by simp)] at head
          exact head
        refine ⟨?_, tail.mp ?_⟩
        · apply MvPolynomial.ext
          intro m
          rw [MvPolynomial.coeff_map]
          by_cases hm : m ∈ l
          · rw [List.map_map, List.map_inj_left] at e
            exact (e m hm).symm
          · have hp : m ∉ p.support := fun h => hm (hf p (by simp) m h)
            have hq : m ∉ q.support := fun h => hm (hg q (by simp) m h)
            rw [MvPolynomial.notMem_support_iff.mp hp, MvPolynomial.notMem_support_iff.mp hq,
              map_zero]
        · rw [e] at h
          exact List.append_cancel_left h
      · rintro ⟨rfl, h⟩
        rw [tail.mpr h]
        simp [List.map_map, Function.comp_def, MvPolynomial.coeff_map]

@[effect] theorem can_galois_test :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT k : ℕ, INPUT f g : Eqns k, getE (GaloisTest K f g)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro K _ hK k f g
  let s := (f ++ g.drop f.length).toFinset.biUnion fun p => p.support
  eff_have hs : getE s
  · unfold s
    eff
  eff_have ht : listAll {m // m ∈ s}
  · eff
  eff_obtain t h := ht
  let l := t.map Subtype.val
  eff_have hl : getE l
  · unfold l
    eff
  eff_obtain orbit ho := can_GK_orbit K (f.flatMap fun p => l.map fun m => p.coeff m)
  · eff
  · eff
  eff_via g = f ++ g.drop f.length ∧ (g.drop f.length).length = f.length ∧
    ((g.drop f.length).flatMap fun p => l.map fun m => p.coeff m) ∈ orbit
  · eff
  · apply propext
    have cover : ∀ p ∈ f ++ g.drop f.length, ∀ m ∈ p.support, m ∈ l := by
      intro p hp m hm
      have hm' : m ∈ s := Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, hm⟩
      exact List.mem_map.mpr ⟨⟨m,hm'⟩,h _,rfl⟩
    have eq := fun σ => match_coefficients l σ f (g.drop f.length)
      (fun p hp => cover p (List.mem_append.mpr (.inl hp)))
      (fun p hp => cover p (List.mem_append.mpr (.inr hp)))
    rw [ho]
    constructor
    · rintro ⟨he,hlen,σ,hσ⟩
      exact ⟨σ⁻¹, he.trans (congrArg (fun u => f ++ u) ((eq σ.val hlen).mp hσ))⟩
    · rintro ⟨σ,he⟩
      have hd : g.drop f.length = f.map (MvPolynomial.map σ.val.symm.toRingHom) := by
        rw [he, galoisCut, List.drop_left]
      have hlen : (g.drop f.length).length = f.length := by simp [hd]
      refine ⟨?_, hlen, σ⁻¹, (eq (σ⁻¹).val hlen).mpr hd⟩
      rw [hd]
      exact he

#print axioms can_galois_test
end Positive

