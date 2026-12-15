import Mathlib

namespace Q478.External

def literalTuples (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => (List.range n).flatMap fun i => (literalTuples n d).map (i :: ·)

open Primrec in
theorem literalTuples_computable : Computable₂ literalTuples := by
  have hs : Primrec₂ (fun z : ℕ × ℕ => fun t : ℕ × List (List ℕ) =>
      (List.range z.1).flatMap fun i => t.2.map (i :: ·)) := by
    exact .mk ((list_range.comp (fst.comp fst)).list_flatMap
      (.mk ((snd.comp (snd.comp fst)).list_map
        (.mk (list_cons.comp (snd.comp fst) snd)))))
  have hr : Primrec (fun z : ℕ × ℕ => literalTuples z.1 z.2) := by
    refine (Primrec.nat_rec' snd (const ([[]] : List (List ℕ))) hs).of_eq ?_
    rintro ⟨n, d⟩
    dsimp
    induction d <;> simp [literalTuples, *]
  exact .mk hr.to_comp

theorem literalTuples_nodup (n d : ℕ) : (literalTuples n d).Nodup := by
  induction d with
  | zero => simp [literalTuples]
  | succ d ih =>
    rw [literalTuples, List.nodup_flatMap]
    refine ⟨fun i _ => ih.map (by intro a b h; exact (List.cons.inj h).2), ?_⟩
    apply List.nodup_range.imp
    intro i j hij l hi hj
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, _, he⟩ := List.mem_map.mp hj
    exact hij (List.cons.inj he).1.symm

theorem literalTuples_mem (n d : ℕ) (l : List ℕ) :
    l ∈ literalTuples n d ↔ ∃ f : Fin d → Fin n, List.ofFn (fun a => (f a).val) = l := by
  induction d generalizing l with
  | zero =>
    constructor
    · intro h
      obtain rfl : l = [] := by simpa [literalTuples] using h
      exact ⟨Fin.elim0, by simp⟩
    · rintro ⟨f, rfl⟩
      simp [literalTuples]
  | succ d ih =>
    rw [literalTuples, List.mem_flatMap]
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨f, rfl⟩ := (ih u).mp hu
      refine ⟨Fin.cons (⟨i, List.mem_range.mp hi⟩ : Fin n) f, ?_⟩
      simp [List.ofFn_succ]
    · rintro ⟨f, rfl⟩
      refine ⟨(f 0).val, List.mem_range.mpr (f 0).isLt, List.mem_map.mpr ?_⟩
      refine ⟨_, (ih _).mpr ⟨fun a => f a.succ, rfl⟩, ?_⟩
      simp only [List.ofFn_succ]

theorem literalTuples_spec (n d : ℕ) :
    ∃ r : ℕ, ∃ e : Fin r ≃ (Fin d → Fin n),
      literalTuples n d = List.ofFn (fun j => List.ofFn (fun a => (e j a).val)) := by
  let l := literalTuples n d
  have hx : ∀ j : Fin l.length, ∃ f : Fin d → Fin n,
      List.ofFn (fun a => (f a).val) = l.get j :=
    fun j => (literalTuples_mem n d _).mp (List.get_mem l j)
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro i j he
    apply (literalTuples_nodup n d).injective_get
    change l.get i = l.get j
    rw [← hf i, ← hf j, he]
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((literalTuples_mem n d _).mpr ⟨g, rfl⟩)
    refine ⟨j, ?_⟩
    have he := List.ofFn_injective ((hf j).trans hj)
    exact funext fun a => Fin.ext (congrFun he a)
  refine ⟨l.length, Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  change l = List.ofFn (fun j => List.ofFn (fun a => (f j a).val))
  exact (List.ofFn_get l).symm.trans (congrArg List.ofFn (funext hf).symm)

#print axioms literalTuples_spec
#print axioms literalTuples_computable

end Q478.External
