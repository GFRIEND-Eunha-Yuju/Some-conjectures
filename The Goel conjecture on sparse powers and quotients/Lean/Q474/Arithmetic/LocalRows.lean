import Q474.Arithmetic.LocalizedFactors
import Q474.Decision.JointFactors

namespace Q474.Arithmetic
open scoped Classical
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
  {f : R →+* S} {t : R} {x y : S} {l : List R}

theorem prime_from_local_list {p : S} (hp : Prime p)
    (hl : LocalFactorList f t x l) (hd : p ∣ x) :
    ∃ a ∈ l, Associated p (f a) := by
  have h := hd.trans hl.1.dvd'
  have hall := hl.2
  clear hl hd
  induction l with
  | nil => simp only [List.prod_nil,map_one] at h; exact (hp.not_dvd_one h).elim
  | cons a l ih =>
    rw [List.prod_cons,map_mul] at h
    rcases hp.dvd_or_dvd h with h | h
    · exact ⟨a,List.mem_cons_self ..,hp.irreducible.associated_of_dvd
        (hall a (List.mem_cons_self ..)).2.2.irreducible h⟩
    · obtain ⟨b,hb,hb'⟩ := ih h (fun b hb => hall b (List.mem_cons_of_mem _ hb))
      exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

theorem replace_local_units {n : ℕ} {p q : Fin n → S} (h : ∀ i, Associated (p i) (q i))
    (e : Fin n → ℕ) {u : S} (hu : IsUnit u) (he : x = u * ∏ i, p i ^ e i) :
    ∃ a b : S, a * b = 1 ∧ x = a * ∏ i, q i ^ e i := by
  choose c hc using fun i => (h i).symm
  let a := u * ∏ i, (c i : S) ^ e i
  have ha : IsUnit a := by
    apply hu.mul
    exact ⟨∏ i, c i ^ e i,by rw [Units.coe_prod]; simp only [Units.val_pow_eq_pow_val]⟩
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ha
  refine ⟨a,b,hb,?_⟩
  unfold a
  rw [he,mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow,mul_comm,hc]

abbrev FactorRows (R : Type) := List (R × ℕ × ℕ)

def rowEntry (s : FactorRows R) (i : Fin s.length) := s.get i

def LocalRows (f : R →+* S) (l : List R) (x y : S)
    (s : FactorRows R) (a b c d : S) : Prop :=
  a * b = 1 ∧ c * d = 1 ∧
  (∀ i, (rowEntry s i).1 ∈ l ∧ 0 < (rowEntry s i).2.1 + (rowEntry s i).2.2) ∧
  (∀ i j, i ≠ j → ¬ (rowEntry s i).1 ∣ (rowEntry s j).1) ∧
  x = a * ∏ i, f (rowEntry s i).1 ^ (rowEntry s i).2.1 ∧
  y = c * ∏ i, f (rowEntry s i).1 ^ (rowEntry s i).2.2

theorem local_rows_exists [UniqueFactorizationMonoid S] (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : LocalFactorList f t (x * y) l) :
    ∃ z : FactorRows R × S × S × S × S,
      LocalRows f l x y z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  obtain ⟨n,p,e,g,u,v,hu,hv,hp,hdis,hpos,he,hg,_⟩ := Decision.joint_factors hx hy
  have h (i) : p i ∣ x * y := by
    rw [he,hg,mul_mul_mul_comm,← Finset.prod_mul_distrib]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun j => p j ^ e j * p j ^ g j) (Finset.mem_univ i))
    rw [← pow_add]
    exact dvd_pow_self _ (hpos i).ne'
  choose q hq hq' using fun i => prime_from_local_list (hp i) hl (h i)
  obtain ⟨a,b,hab,hx'⟩ := replace_local_units hq' e hu he
  obtain ⟨c,d,hcd,hy'⟩ := replace_local_units hq' g hv hg
  have hd (i j) (hij : i ≠ j) (hd : q i ∣ q j) : False :=
    hdis i j hij ((hp i).irreducible.associated_of_dvd (hp j).irreducible
      ((hq' i).dvd.trans ((map_dvd f hd).trans (hq' j).dvd')))
  obtain ⟨s,hs,hget⟩ : ∃ s : FactorRows R, ∃ h : s.length = n,
      ∀ i, rowEntry s i = (q (Fin.cast h i),e (Fin.cast h i),g (Fin.cast h i)) := by
    refine ⟨List.ofFn fun i => (q i,e i,g i),List.length_ofFn,?_⟩
    intro i
    simp only [rowEntry,List.get_eq_getElem,List.getElem_ofFn]
    rfl
  subst n
  refine ⟨(s,a,b,c,d),?_⟩
  simp only [LocalRows,hget,Fin.cast_refl]
  exact ⟨hab,hcd,fun i => ⟨hq i,hpos i⟩,hd,hx',hy'⟩

end
end Q474.Arithmetic


