import JoinAttach
import JoinSew
import JoinCard
import JoinReps
import JoinPerm
import CyclesReps
namespace Q404
open scoped Classical
set_option maxHeartbeats 1600000 in
theorem join_bound {N h M k J : ℕ} [NeZero N] [NeZero h] (hJ : 0<J) (hm : 0<M)
    (sz : 2*(h+M) ≤ N) (sz' : N ≤ 2*(h+M)+1)
    (hall : ∀ L R : Finset (Fin h), L.card = R.card → L.card ≤ k+M/J+1 →
      ∃ f : {x : Fin h // x ∉ L} ≃ {y : Fin h // y ∉ R},
        ∀ x : {x : Fin h // x ∉ L}, primeEdge x.val.val (f x).val.val)
    (ham : ∀ p : Equiv.Perm (Fin h), ∃ σ : Equiv.Perm (Fin h),
      (∀ i, primeEdge i.val (p (σ i)).val) ∧ ∀ i j, σ.SameCycle i j)
    (neighbors : ∀ v : ℕ, 2*h ≤ v → v < N → ∀ b : ℕ, b < 2 → v % 2 + b = 1 →
      k+M/J+2 ≤ (Finset.univ.filter (fun i : Fin h => Nat.Prime (v+2*i.val+b+2))).card)
    (G : Finset (Equiv.Perm (Fin M) × Equiv.Perm (Fin M)))
    (hg : ∀ p ∈ G, (∀ i, primeEdge (h+(p.1 i).val) (h+i.val)) ∧
      (∀ i, primeEdge (h+(p.2 i).val) (h+i.val)) ∧ ¬ ShortPacked (p.1⁻¹*p.2) J k) :
    G.card ≤ Guy.A N * (N+1)^(2*(2*h+k+M/J+2)) := by
  apply count_join G (fun p => ⇑(mainPerm sz p))
  · intro p q eq
    exact mainPerm_injective sz (Equiv.ext (congrFun eq))
  intro p hp
  obtain ⟨hp₁,hp₂,hshort⟩ := hg p hp
  obtain ⟨R,hr,hr'⟩ := exists_reps hJ hshort
  rw [Fintype.card_fin] at hr
  let g := mainPerm sz p
  let last : Fin N := ⟨N-1,by omega⟩
  have hl : last.val+1=N := by simp only [last]; omega
  let U : Set (Fin N) := {x | 2*h ≤ x.val}
  obtain ⟨S,hs,hls,hst,hsm⟩ := mainPerm_reps sz sz' p R hr' last hl (by omega)
  obtain ⟨T,hts,hlt,meet,uniq⟩ := thin_reps g U S last hls hsm
  have hk : T.card ≤ k+M/J+1 := by have := Finset.card_le_card hts; omega
  have ho : ∀ t ∈ T, 2*h ≤ t.val ∧ (t ≠ last → t.val % 2 = 1) := by
    intro t ht
    rcases hst t (hts ht) with ⟨i,rfl⟩ | e
    · simp only [mE]; omega
    · exact ⟨by omega, fun hn => (hn (Fin.ext (by omega))).elim⟩
  have he : ∀ t ∈ T, 2*h ≤ (g t).val ∧ (g t).val % 2 = 0 := by
    intro t ht
    rcases hst t (hts ht) with ⟨i,rfl⟩ | e
    · simp only [g,mainPerm_E,mO]; omega
    · rw [show g t = t from mainPerm_fix sz p t (.inr e.ge)]; omega
  obtain ⟨a,b,ha,hb,ha0,hap,hbp⟩ := attach T last hlt hk g ho he neighbors
  obtain ⟨q,hq,hqe⟩ := extend_assignment a b ha hb (by simpa using hk : Fintype.card T ≤ k+M/J+1)
    (fun i j => primeEdge i.val j.val) hall
  obtain ⟨σ,hσ,hcy⟩ := ham q
  let o : Fin h → Fin N := fun i => ⟨2*i.val,by omega⟩
  let e : Fin h → Fin N := fun i => ⟨2*i.val+1,by omega⟩
  have hu : ∀ x, x ∈ U ↔ (∀ i, x ≠ o i) ∧ ∀ i, x ≠ e i := by
    intro x
    change 2*h ≤ x.val ↔ _
    constructor
    · intro hx
      constructor <;> rintro i rfl <;> simp only [o,e] at hx <;> omega
    · rintro ⟨ho',he'⟩
      by_contra hn
      let i : Fin h := ⟨x.val/2, by omega⟩
      have a' := ho' i
      have b' := he' i
      have a'' := mt (@Fin.ext N x (o i)) a'
      have b'' := mt (@Fin.ext N x (e i)) b'
      simp only [i,o,e] at a'' b''
      omega
  have gu : ∀ x ∈ U, g x ∈ U := by
    intro x hx
    change 2*h ≤ x.val at hx
    change 2*h ≤ (g x).val
    by_contra! h
    have := g.injective (show g (g x) = g x from mainPerm_fix sz p _ (.inl h))
    rw [this] at h
    omega
  obtain ⟨f,fc,fu,ft,fb,fq,fo⟩ := sew U o e
    (by intro i j h; simp only [o,Fin.mk.injEq] at h; omega)
    (by intro i j h; simp only [e,Fin.mk.injEq] at h; omega)
    (by intro i j h; simp only [o,e,Fin.mk.injEq] at h; omega)
    hu g gu T (fun t ht => (ho t ht).1) meet uniq a b ha hb q σ hq hcy
  have fl : ∀ i : Fin N, i.val+1=N → (f i).val=0 := by
    intro i hi
    have eq : i = last := Fin.ext (by omega)
    rw [eq,show f last = _ from ft ⟨last,hlt⟩,ha0]
    simp [o]
  refine ⟨f,close f fc fl ?_,?_,fl⟩
  · intro x hx
    by_cases xu : x ∈ U
    · by_cases xt : x ∈ T
      · rw [show f x = _ from ft ⟨x,xt⟩]
        exact hap ⟨x,xt⟩ (by change x ≠ last; omega)
      rw [fu x xu xt]
      change 2*h ≤ x.val at xu
      rcases main_split sz x xu (by omega) with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · simp only [g,mainPerm_E]; simp only [mE,mO]
        convert hp₂ i using 1
        unfold primeEdge
        ring_nf
      · obtain ⟨i,rfl⟩ := p.1.surjective j
        simp only [g,mainPerm_O]; simp only [mO,mE]
        convert hp₁ i using 1
        unfold primeEdge
        ring_nf
    rw [hu] at xu
    push Not at xu
    by_cases xo : ∃ i, x = o i
    · obtain ⟨i,rfl⟩ := xo
      rw [fo]
      simp only [o,e]
      convert hσ i using 1
      unfold primeEdge
      ring_nf
    obtain ⟨j,rfl⟩ := xu (not_exists.mp xo)
    obtain ⟨i,rfl⟩ := q.surjective j
    by_cases it : ∃ t, a t = i
    · obtain ⟨t,rfl⟩ := it
      rw [hq,fb]
      simp only [e]
      convert hbp t using 2
      omega
    rw [fq i (not_exists.mp it)]
    simp only [o,e]
    convert hqe i (not_exists.mp it) using 1
    unfold primeEdge
    ring_nf
  · let L := Finset.univ.filter (fun i : Fin N => i.val < 2*h)
    have lc : L.card ≤ 2*h := by
      refine Finset.card_le_card_of_injOn (fun i : Fin N => i.val) (t := Finset.range (2*h)) ?_ ?_ |>.trans ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · exact Fin.val_injective.injOn
      · simp
    refine (Finset.card_le_card (t := L ∪ T) ?_).trans ((Finset.card_union_le _ _).trans (by omega))
    intro i hi
    by_cases it : i ∈ T
    · exact Finset.mem_union_right _ it
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    by_contra! h
    exact (Finset.mem_filter.mp hi).2 (fu _ h it)
end Q404


