import JoinClose
import JoinChoose

namespace Q404

theorem sew {N h : ℕ} (U : Set (Fin N)) (o e : Fin h → Fin N)
    (ho : Function.Injective o) (he : Function.Injective e)
    (hd : ∀ i j, o i ≠ e j)
    (hu : ∀ x, x ∈ U ↔ (∀ i, x ≠ o i) ∧ ∀ i, x ≠ e i)
    (g : Equiv.Perm (Fin N)) (gu : ∀ x ∈ U, g x ∈ U)
    (T : Finset (Fin N)) (ht : ∀ t ∈ T, t ∈ U)
    (meet : ∀ x ∈ U, ∃ t ∈ T, g.SameCycle x t)
    (uniq : ∀ s ∈ T, ∀ t ∈ T, g.SameCycle s t → s=t)
    (a b : T → Fin h) (ha : Function.Injective a) (_hb : Function.Injective b)
    (p σ : Equiv.Perm (Fin h)) (hp : ∀ i, p (a i)=b i)
    (hσ : ∀ i j, σ.SameCycle i j) :
    ∃ f : Fin N → Fin N,
      (∀ S : Set (Fin N), S.Nonempty → (∀ x ∈ S, f x ∈ S) → ∀ x, x ∈ S) ∧
      (∀ x ∈ U, x ∉ T → f x = g x) ∧
      (∀ t : T, f t.val = o (a t)) ∧
      (∀ t : T, f (e (b t)) = g t.val) ∧
      (∀ i, (∀ t, a t ≠ i) → f (e (p i)) = o i) ∧
      (∀ i, f (o i) = e (p (σ i))) := by
  classical
  let next (i : Fin h) : Fin N :=
    if ht' : ∃ t, a t = i then g ht'.choose.val else o i
  let f (x : Fin N) : Fin N :=
    if hi : ∃ i, o i = x then e (p (σ hi.choose))
    else if hj : ∃ j, e (p j) = x then next hj.choose
    else if hx : x ∈ T then o (a ⟨x,hx⟩) else g x
  have fo (i : Fin h) : f (o i) = e (p (σ i)) := by
    have hi : ∃ j, o j = o i := ⟨i,rfl⟩
    simp only [f, dif_pos hi, ho hi.choose_spec]
  have fe (i : Fin h) : f (e (p i)) = next i := by
    have hi : ∃ j, e (p j) = e (p i) := ⟨i,rfl⟩
    have hn : ¬ ∃ j, o j = e (p i) := fun ⟨j,hj⟩ => hd j _ hj
    simp only [f, dif_neg hn, dif_pos hi, p.injective (he hi.choose_spec)]
  have fu (x) (hx : x ∈ U) : f x = if hm : x ∈ T then o (a ⟨x,hm⟩) else g x := by
    have hn : ¬ ∃ j, o j = x := fun ⟨j,hj⟩ => ((hu x).mp hx).1 j hj.symm
    have hn' : ¬ ∃ j, e (p j) = x := fun ⟨j,hj⟩ => ((hu x).mp hx).2 _ hj.symm
    simp only [f, dif_neg hn, dif_neg hn']
  have fg : ∀ x ∈ U, x ∉ T → f x = g x := by
    intro x hx hm
    rw [fu x hx, dif_neg hm]
  have ft (t : T) : f t.val = o (a t) := by
    rw [fu _ (ht _ t.property), dif_pos t.property]
  have fb (t : T) : f (e (b t)) = g t.val := by
    have hx : ∃ u, a u = a t := ⟨t,rfl⟩
    rw [← hp, fe]
    simp only [next, dif_pos hx, ha hx.choose_spec]
  have free (i : Fin h) (hi : ∀ t, a t ≠ i) : f (e (p i)) = o i := by
    have hx : ¬ ∃ t, a t = i := fun ⟨t,h⟩ => hi t h
    rw [fe]
    simp only [next, dif_neg hx]
  refine ⟨f, ?_, fg, ft, fb, free, fo⟩
  intro S hne hs
  have reach (x : Fin N) (hx : x ∈ S) (hxu : x ∈ U) (t : T)
      (hc : g.SameCycle x t.val) : t.val ∈ S := by
    by_contra hn
    have hh : ∀ y ∈ {y | y ∈ S ∧ y ∈ U ∧ g.SameCycle y t.val},
        g y ∈ {y | y ∈ S ∧ y ∈ U ∧ g.SameCycle y t.val} := by
      rintro y ⟨hy,hyu,hyc⟩
      have hy' : y ∉ T := fun h => hn (uniq y h _ t.property hyc ▸ hy)
      exact ⟨fg y hyu hy' ▸ hs y hy, gu _ hyu, hyc.symm.apply_right.symm⟩
    exact hn (close_cycle g _ hh ⟨hx,hxu,hc⟩ hc).1
  have cross (i : Fin h) (hi : e (p i) ∈ S) : o i ∈ S := by
    by_cases hij : ∃ t, a t = i
    · obtain ⟨t,rfl⟩ := hij
      rw [hp] at hi
      have hg := hs _ hi
      rw [fb] at hg
      have hh := hs _ (reach _ hg (gu _ (ht _ t.property)) t
        (Equiv.Perm.SameCycle.refl g t.val).apply_right.symm)
      rwa [ft] at hh
    · rw [← free i (not_exists.mp hij)]
      exact hs _ hi
  have first : ∃ i, o i ∈ S := by
    obtain ⟨x,hx⟩ := hne
    by_cases hx' : x ∈ U
    · obtain ⟨t,ht',hc⟩ := meet x hx'
      have hf := hs _ (reach x hx hx' ⟨t,ht'⟩ hc)
      refine ⟨a ⟨t,ht'⟩, ?_⟩
      rwa [← ft]
    · rw [hu] at hx'
      by_contra hn
      apply hx'
      refine ⟨fun i h => hn ⟨i,h ▸ hx⟩, ?_⟩
      intro j hj
      obtain ⟨i,rfl⟩ := p.surjective j
      exact hn ⟨i,cross i (hj ▸ hx)⟩
  obtain ⟨i,hi⟩ := first
  have os (j : Fin h) : o j ∈ S := by
    apply close_cycle σ {l | o l ∈ S} _ hi (hσ i j)
    intro l hl
    apply cross
    rw [← fo]
    exact hs _ hl
  have es (j : Fin h) : e j ∈ S := by
    obtain ⟨k,rfl⟩ := p.surjective j
    obtain ⟨l,rfl⟩ := σ.surjective k
    rw [← fo]
    exact hs _ (os l)
  intro x
  by_contra hn
  have hx : x ∈ U := (hu _).mpr ⟨fun j hj => hn (hj.symm ▸ os j),
    fun j hj => hn (hj.symm ▸ es j)⟩
  obtain ⟨t,ht',hc⟩ := meet x hx
  have cl : ∀ y ∈ S ∩ U, g y ∈ S ∩ U := by
    rintro y ⟨hy,hyu⟩
    refine ⟨?_,gu _ hyu⟩
    by_cases hm : y ∈ T
    · exact fb ⟨y,hm⟩ ▸ hs _ (es (b ⟨y,hm⟩))
    · rw [← fg y hyu hm]
      exact hs _ hy
  have hg := hs _ (es (b ⟨t,ht'⟩))
  rw [fb] at hg
  exact hn (close_cycle g _ cl ⟨hg,gu _ (ht _ ht')⟩ hc.apply_right.symm).1
end Q404

