import TreeBase

namespace Walsh.Code
open Finset
noncomputable section
open scoped Classical

variable {α : Type}

def branches (A : ℕ → Finset α) (n : ℕ) : Finset (α × α) :=
  (range (n+1)).biUnion (fun i => A i ×ˢ A (n-i))

def pairs (A : ℕ → Finset α) (n : ℕ) : Finset (Sym2 α) :=
  (branches A n).image (fun p => s(p.1,p.2))

theorem mem_pairs (A : ℕ → Finset α) (n : ℕ) (x y : α) :
    s(x,y) ∈ pairs A n ↔ ∃ i ≤ n, x ∈ A i ∧ y ∈ A (n-i) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hp
    have := mem_range.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    change s(a,b) = s(x,y) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨i,by omega,ha,hb⟩
    · exact ⟨n-i,by omega,hb,by rw [show n-(n-i)=i by omega]; exact ha⟩
  · rintro ⟨i,hi,hx,hy⟩
    exact mem_image.mpr ⟨(x,y),mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
      mem_product.mpr ⟨hx,hy⟩⟩,rfl⟩

private theorem swap_count (S : Finset (α × α)) (hs : ∀ p ∈ S, p.swap ∈ S) :
    2 * (S.image (fun p => s(p.1,p.2))).card =
      S.card + (S.filter (fun p => p.1 = p.2)).card := by
  let g := fun p : α × α => s(p.1,p.2)
  let f := fun p : α × α => 1 + if p.1 = p.2 then 1 else 0
  have hd : ∀ q ∈ S.image g, (∑ p ∈ S with g p = q, f p) = 2 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have eq : S.filter (fun x => g x = g p) = {p,p.swap} := by
      ext x
      simp only [mem_filter, g, Sym2.mk_eq_mk_iff, mem_insert, mem_singleton]
      exact ⟨And.right, fun h => ⟨by rcases h with rfl | rfl; exact hp; exact hs _ hp,h⟩⟩
    rw [eq]
    by_cases he : p.1 = p.2
    · have h : p.swap = p := Prod.ext he.symm he
      simp [h,f,he]
    · have h : p ≠ p.swap := fun hh => he (congrArg Prod.fst hh)
      rw [sum_insert (by simpa using h),sum_singleton]
      simp [f,he,Ne.symm he]
  have hv := sum_fiberwise_of_maps_to (s:=S) (t:=S.image g) (g:=g)
    (fun _ h => mem_image_of_mem g h) f
  rw [sum_congr rfl hd] at hv
  simpa only [f, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one,
    mul_comm 2, g] using hv

theorem pairs_card (A : ℕ → Finset α) (h : ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (ha : ∀ i, ((A i).card : ℝ) = rHeight i h) (n : ℕ) :
    ((pairs A n).card : ℝ) = bHeight n h := by
  have hs (p : α × α) (hp : p ∈ branches A n) : p.swap ∈ branches A n := by
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hp
    have := mem_range.mp hi
    obtain ⟨ha',hb'⟩ := mem_product.mp hm
    refine mem_biUnion.mpr ⟨n-i,mem_range.mpr (by omega),mem_product.mpr ⟨hb',?_⟩⟩
    rw [show n-(n-i) = i by omega]
    exact ha'
  have h1 : ((branches A n).card : ℝ) =
      ∑ k ∈ range (n+1), rHeight k h * rHeight (n-k) h := by
    unfold branches
    rw [card_biUnion]
    · simp only [card_product,Nat.cast_sum,Nat.cast_mul,ha]
    · intro i _ j _ hij
      exact disjoint_left.mpr fun p hp hq =>
        disjoint_left.mp (hd i j hij) (mem_product.mp hp).1 (mem_product.mp hq).1
  have hdiag : (branches A n).filter (fun p => p.1 = p.2) =
      if Even n then (A (n/2)).image (fun a => (a,a)) else ∅ := by
    ext ⟨a,b⟩
    rw [mem_filter]
    constructor
    · rintro ⟨hm,he⟩
      change a = b at he
      subst b
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hm
      have := mem_range.mp hi
      have hi' : i = n-i := by
        by_contra hne
        exact disjoint_left.mp (hd _ _ hne) (mem_product.mp hp).1 (mem_product.mp hp).2
      rw [ite_eq_left (show Even n from ⟨i, by omega⟩), show n/2 = i by omega]
      exact mem_image.mpr ⟨a,(mem_product.mp hp).1,rfl⟩
    · split
      · next he =>
          intro hm
          obtain ⟨i,hi⟩ := he
          obtain ⟨c,hc,hcp⟩ := mem_image.mp hm
          rw [← hcp]
          rw [show n/2 = i by omega] at hc
          exact ⟨mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),by rw [show n-i=i by omega]; exact mem_product.mpr ⟨hc,hc⟩⟩,rfl⟩
      · simp
  have hc := swap_count _ hs
  rw [hdiag] at hc
  have hej : Function.Injective (fun a : α => (a,a)) := fun _ _ hh => congrArg Prod.fst hh
  have hcr := congrArg (fun t : ℕ => (t:ℝ)) hc
  unfold bHeight pairs
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm]
  split <;> rename_i he <;> simpa [he,card_image_of_injective _ hej,h1,ha] using hcr
end
end Walsh.Code
