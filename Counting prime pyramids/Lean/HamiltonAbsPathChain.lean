import HamiltonAbsPath
import HamiltonAbsBase
namespace Q404
variable {α : Type} [Fintype α] [DecidableEq α]
theorem robustChain (E : α → α → Prop) (x y : α) (B : Finset α) (k : ℕ) (ν τ γ : ℝ)
    (hxy : x ≠ y) (hν : 0 < ν) (hτ : ν ≤ τ) (hγ : 2*τ ≤ γ)
    (hk : 1 ≤ (k:ℝ)*ν) (hb : (B.card:ℝ)+k+3 < ν*Fintype.card α)
    (ho : Robust E ν τ) (hd : MinDegree E γ) (hd' : MinDegree (flip E) γ) :
    ∃ S, Chain E x y S ∧ S.card ≤ k+2 ∧ Disjoint (S \ {x,y}) B := by
  obtain ⟨f,hx,hy,hi,he,hb'⟩ := robustPath (fun _ => E) x y B k ν τ γ hxy hν hτ hγ hk hb
    (fun _ => ho) (fun _ => hd) (fun _ => hd')
  let l := List.ofFn (fun i : Fin (k+2) => f i.val)
  refine ⟨l.toFinset, ⟨l, ?_, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    apply Fin.ext
    exact hi (show i.val ≤ k+1 by omega) (show j.val ≤ k+1 by omega) h
  · simp [l,List.ofFn_succ,hx]
  · unfold l; rw [List.ofFn_succ']; simp only [List.concat_eq_append, List.getLast?_concat, Fin.val_last, hy]
  · rw [List.isChain_iff_getElem]
    intro i h
    simp [l] at h
    simpa only [l, List.getElem_ofFn] using he i (by omega)
  · simpa [l] using l.toFinset_card_le
  · rw [Finset.disjoint_left]
    intro z hz hB
    simp only [Finset.mem_sdiff, List.mem_toFinset, l, List.mem_ofFn, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨⟨i,rfl⟩,h1,h2⟩ := hz
    apply hb' i.val _ _ hB
    · by_contra! h
      apply h1
      rwa [show i.val = 0 by omega]
    · by_contra! h
      apply h2
      rwa [show i.val = k+1 by omega]
end Q404




