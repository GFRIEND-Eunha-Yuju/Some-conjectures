import Mathlib.Computability.Partrec
import Mathlib.Order.WellFounded

/-! Iterative traversal of the tree of exceptional strata. The only stored
state is a list of nodes and the largest local cutoff seen so far. -/

namespace Q474.Geometry

variable {C : Type*}

def descentAdvance (step : C →. (ℕ × List C)) :
    (List C × ℕ) →. (ℕ ⊕ (List C × ℕ)) :=
  fun s => Option.casesOn s.1.head? (Part.some (Sum.inl s.2))
    (fun c => (step c).map fun r => Sum.inr (r.2 ++ s.1.tail, max s.2 r.1))

noncomputable def descentRun (step : C →. (ℕ × List C)) : C →. ℕ :=
  fun c => PFun.fix (descentAdvance step) ([c], 0)

theorem descentAdvance_partrec [Primcodable C] (step : C →. (ℕ × List C))
    (h : Partrec step) : Partrec (descentAdvance step) := by
  have hpush : Computable₂ (fun (s : (List C × ℕ) × C) (r : ℕ × List C) =>
      (Sum.inr (r.2 ++ s.1.1.tail, max s.1.2 r.1) : ℕ ⊕ (List C × ℕ))) :=
    (Primrec.sumInr.comp ((Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_tail.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      (Primrec.nat_max.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)))).to_comp.to₂
  exact Partrec.optionCasesOn_right (Primrec.list_head?.comp Primrec.fst).to_comp
    (Primrec.sumInl.comp Primrec.snd).to_comp
    ((h.comp Computable.snd).map hpush).to₂

theorem descentRun_partrec [Primcodable C] (step : C →. (ℕ × List C))
    (h : Partrec step) : Partrec (descentRun step) :=
  (Partrec.fix (descentAdvance_partrec step h)).comp
    (((Primrec.list_cons.comp Primrec.id (Primrec.const [])).pair (Primrec.const 0)).to_comp)

private theorem descent_traverse (f : (List C × ℕ) →. ℕ)
    (hits : C → ℕ → Prop) (children : List C)
    (h : ∀ d ∈ children, ∀ tail b, ∃ u : ℕ, b ≤ u ∧
      f (d :: tail, b) = f (tail, u) ∧ ∀ m, hits d m → m ≤ u)
    (tail : List C) (b : ℕ) :
    ∃ u : ℕ, b ≤ u ∧ f (children ++ tail, b) = f (tail, u) ∧
      ∀ d ∈ children, ∀ m, hits d m → m ≤ u := by
  induction children generalizing b with
  | nil => exact ⟨b, le_rfl, rfl, by simp⟩
  | cons c cs ih =>
    obtain ⟨v, hv, he, hc⟩ := h c List.mem_cons_self (cs ++ tail) b
    obtain ⟨u, hu, he', hcs⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) v
    refine ⟨u, hv.trans hu, he.trans he', ?_⟩
    intro d hd m hm
    rcases List.mem_cons.mp hd with rfl | h'
    · exact (hc m hm).trans hu
    · exact hcs d h' m hm

theorem descentRun_correct {A : Type*} [Preorder A] [WellFoundedLT A]
    (step : C →. (ℕ × List C)) (rank : C → A)
    (valid : C → Prop) (hits : C → ℕ → Prop)
    (h : ∀ c, valid c → ∃ b children, (b, children) ∈ step c ∧
      (∀ d ∈ children, valid d ∧ rank d < rank c) ∧
      (∀ m, hits c m → b < m → ∃ d ∈ children, hits d m))
    (c : C) (hc : valid c) :
    ∃ u ∈ descentRun step c, ∀ m, hits c m → m ≤ u := by
  let f := PFun.fix (descentAdvance step)
  have visits : ∀ a : A, ∀ x, rank x = a → valid x → ∀ tail b, ∃ u : ℕ, b ≤ u ∧
      f (x :: tail, b) = f (tail, u) ∧ ∀ m, hits x m → m ≤ u := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro x hx hv tail b
      obtain ⟨n, children, hs, hd, hh⟩ := h x hv
      have he : f (x :: tail, b) = f (children ++ tail, max b n) := by
        apply PFun.fix_fwd_eq
        exact Part.mem_map (fun r : ℕ × List C =>
          (Sum.inr (r.2 ++ tail, max b r.1) : ℕ ⊕ (List C × ℕ))) hs
      obtain ⟨u, hu, he', hm⟩ := descent_traverse f hits children
        (fun d hmem => ih (rank d) (lt_of_lt_of_eq (hd d hmem).2 hx) d rfl (hd d hmem).1)
        tail (max b n)
      refine ⟨u, (le_max_left _ _).trans hu, he.trans he', ?_⟩
      intro m hmx
      rcases le_or_gt m n with hmn | hnm
      · exact hmn.trans ((le_max_right _ _).trans hu)
      obtain ⟨d, hd', hm'⟩ := hh m hmx hnm
      exact hm d hd' m hm'
  obtain ⟨u, _, he, hu⟩ := visits _ c rfl hc [] 0
  refine ⟨u, ?_, hu⟩
  change u ∈ f ([c], 0)
  rw [he]
  apply PFun.fix_stop
  exact Part.mem_some _

end Q474.Geometry
