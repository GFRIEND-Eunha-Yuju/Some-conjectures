import Q474.Arithmetic.Kronecker

/-! Enumerate all exponent vectors, then all coefficient vectors.
A product of finite sets avoids trying arbitrary subsets of a graph. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

variable {α β γ ι K : Type*} [AddCommMonoid γ] [Field K]

def choiceSums (s : Finset α) (t : Finset β) (k : α → β → γ) : Finset γ :=
  (s.pi fun _ => t).image fun f => ∑ i ∈ s.attach, k i.val (f i.val i.property)

theorem mem_choiceSums (s : Finset α) (t : Finset β) (k : α → β → γ)
    (f : α → β) (h : ∀ i ∈ s, f i ∈ t) :
    (∑ i ∈ s, k i (f i)) ∈ choiceSums s t k := by
  unfold choiceSums
  exact Finset.mem_image.mpr ⟨fun i _ => f i,Finset.mem_pi.mpr h,
    Finset.sum_attach s (fun i => k i (f i))⟩

def exponentBox (s : List ι) (n : ℕ) : Finset (ι →₀ ℕ) :=
  choiceSums s.toFinset (Finset.range (n+1)) Finsupp.single

theorem mem_exponentBox (s : List ι) (hs : ∀ i, i ∈ s) (n : ℕ)
    (u : ι →₀ ℕ) (h : ∀ i, u i ≤ n) : u ∈ exponentBox s n := by
  have he : (∑ i ∈ s.toFinset, Finsupp.single i (u i)) = u := by
    ext i
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr (hs i))]
    · exact Finsupp.single_eq_same
    · intro j _ hne
      exact Finsupp.single_eq_of_ne hne.symm
  exact he ▸ mem_choiceSums s.toFinset (Finset.range (n+1)) Finsupp.single u
    (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (h i)))

def divisorBox (s : List ι) (n : ℕ) (xs : List K) : Finset (MvPolynomial ι K) :=
  choiceSums (exponentBox s n) (0 :: xs).toFinset (fun u c => MvPolynomial.monomial u c)

theorem mem_divisorBox (s : List ι) (hs : ∀ i, i ∈ s) (n : ℕ) (xs : List K)
    (g : MvPolynomial ι K) (hd : g.totalDegree ≤ n)
    (hc : ∀ u ∈ g.support, g.coeff u ∈ xs) : g ∈ divisorBox s n xs := by
  have hsub : g.support ⊆ exponentBox s n := fun u hu =>
    mem_exponentBox s hs n u fun i =>
      (MvPolynomial.monomial_le_degreeOf i hu).trans ((g.degreeOf_le_totalDegree i).trans hd)
  have he : (∑ u ∈ exponentBox s n, MvPolynomial.monomial u (g.coeff u)) = g := by
    rw [← Finset.sum_subset hsub]
    · exact MvPolynomial.support_sum_monomial_coeff g
    · intro u _ hu
      have hz : g.coeff u = 0 := by simpa [MvPolynomial.mem_support_iff] using hu
      rw [hz,map_zero]
  have hm (u : ι →₀ ℕ) (_ : u ∈ exponentBox s n) : g.coeff u ∈ (0 :: xs).toFinset := by
    rw [List.mem_toFinset,List.mem_cons]
    exact or_iff_not_imp_left.mpr fun h => hc u (MvPolynomial.mem_support_iff.mpr h)
  exact he ▸ mem_choiceSums (exponentBox s n) (0 :: xs).toFinset
    (fun u c => MvPolynomial.monomial u c) g.coeff hm

theorem effective_exponentBox :
    Can (ALL (ι : Type*) [ERep ι], decEqE ι ⟶ₑ
      INPUT (s : List ι) (n : ℕ), getE (exponentBox s n)) := by
  eff_intro' ι s n
  unfold exponentBox choiceSums
  eff

theorem effective_divisorBox :
    Can (ALL (ι K : Type*) [Field K] [ERep ι] [ERep K],
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (s : List ι) (n : ℕ) (xs : List K), getE (divisorBox s n xs)) := by
  eff_intro' ι K s n xs
  eff_have : getE (exponentBox s n)
  · eff_apply effective_exponentBox ι s n <;> eff
  unfold divisorBox choiceSums
  eff

end
end Q474.Arithmetic
