import Q476.AlgoEquations

/-! A field specialization of sequences which preserves eventually true
    polynomial identities. No decidability of the maximal ideal is needed. -/
namespace Q476.LimitField
open Filter MvPolynomial
noncomputable section

variable (L : Type*) [Field L]

def negligible : Ideal (ℕ → L) where
  carrier := {x | ∀ᶠ n in atTop, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    change ∀ᶠ n in atTop, x n = 0 at hx
    change ∀ᶠ n in atTop, y n = 0 at hy
    change ∀ᶠ n in atTop, x n + y n = 0
    filter_upwards [hx,hy] with n hn hm
    rw [hn,hm,add_zero]
  smul_mem' := by
    intro r x hx
    change ∀ᶠ n in atTop, x n = 0 at hx
    change ∀ᶠ n in atTop, r n * x n = 0
    filter_upwards [hx] with n hn
    rw [hn,mul_zero]

theorem proper : negligible L ≠ ⊤ := by
  intro h
  have hx : (1 : ℕ → L) ∈ negligible L := h.symm ▸ Submodule.mem_top
  change ∀ᶠ _ : ℕ in atTop, (1 : L) = 0 at hx
  exact one_ne_zero hx.exists.choose_spec

def M := Classical.choose (Ideal.exists_le_maximal (negligible L) (proper L))
instance maximal : (M L).IsMaximal :=
  (Classical.choose_spec (Ideal.exists_le_maximal (negligible L) (proper L))).1

def T := (ℕ → L) ⧸ M L

instance : Field (T L) := Ideal.Quotient.field (M L)

def spec : (ℕ → L) →+* T L := Ideal.Quotient.mk (M L)

theorem spec_zero (f : ℕ → L) (h : ∀ᶠ n in atTop, f n = 0) : spec L f = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (Classical.choose_spec (Ideal.exists_le_maximal (negligible L) (proper L))).2 h

variable {L} {K σ τ : Type*} [Field K] [Algebra K L]

instance algebra : Algebra K (T L) :=
  ((spec L).comp (algebraMap K (ℕ → L))).toAlgebra

def atLimit (x : ℕ → σ → L) : σ → T L := fun i => spec L (fun n => x n i)

theorem eval_atLimit (x : ℕ → σ → L) (p : MvPolynomial σ K) :
    aeval (atLimit x) p = spec L (fun n => aeval (x n) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rw [← map_add]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, hp, atLimit]
    rw [← map_mul]
    rfl

theorem zeros (x : ℕ → σ → L) (p : MvPolynomial σ K)
    (h : ∀ᶠ n in atTop, aeval (x n) p = 0) :
    aeval (atLimit x) p = 0 := by
  rw [eval_atLimit]
  exact spec_zero _ _ h

theorem exists_system (x : ℕ → σ → L) (P : List (Algo.PolyExpr (σ ⊕ τ) K))
    (h : ∀ᶠ n in atTop, ∃ y : τ → L,
          ∀ p ∈ P, aeval (Sum.elim (x n) y) p.toMv = 0) :
    ∃ z : τ → T L, ∀ p ∈ P, aeval (Sum.elim (atLimit x) z) p.toMv = 0 := by
  classical
  have h' (n : ℕ) : ∃ y : τ → L, (∃ u : τ → L,
        ∀ p ∈ P, aeval (Sum.elim (x n) u) p.toMv = 0) →
        ∀ p ∈ P, aeval (Sum.elim (x n) y) p.toMv = 0 := by
    by_cases e : ∃ u : τ → L, ∀ p ∈ P, aeval (Sum.elim (x n) u) p.toMv = 0
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    · exact ⟨0, fun he => (e he).elim⟩
  choose y hy using h'
  refine ⟨atLimit y, ?_⟩
  have he : Sum.elim (atLimit x) (atLimit y) =
      atLimit (fun n => Sum.elim (x n) (y n)) := by
    funext i
    cases i <;> rfl
  rw [he]
  intro p hp
  exact zeros _ _ (h.mono fun n hn => hy n hn p hp)

end
end Q476.LimitField

