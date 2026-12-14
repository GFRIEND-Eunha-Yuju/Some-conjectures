import Q475.RotundPull
import Q475.EACIndependent

namespace Q475

/-- On an irreducible set, a nonconstant regular function takes infinitely
many values. The product of finitely many translated factors cannot vanish. -/
private theorem regular_infinite_range {n : ℕ} (V : Set (Point n)) (hir : Irred V)
    (f : V → ℂ) (hf : f ∈ coord V) (hn : ∀ c : ℂ, ∃ p : V, f p ≠ c) :
    (Set.range f).Infinite := by
  classical
  have avoid (S : Finset ℂ) :
      ∃ g : V → ℂ, g ∈ coord V ∧ g ≠ 0 ∧ ∀ p : V, f p ∈ S → g p = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨p, hp⟩ := hir.1
      refine ⟨1, one_mem _, ?_, by simp⟩
      exact fun h => one_ne_zero (congrFun h (⟨p, hp⟩ : V) : (1 : ℂ) = 0)
    | @insert c S hc ih =>
      obtain ⟨g, hg, hg0, hz⟩ := ih
      have hreg := (coord V).sub_mem hf ((coord V).algebraMap_mem c)
      have hne : f - algebraMap ℂ (V → ℂ) c ≠ 0 := by
        obtain ⟨p, hp⟩ := hn c
        exact fun e => hp (congrFun (sub_eq_zero.mp e) p)
      refine ⟨_, mul_mem hreg hg, hir.2 _ _ hreg hg hne hg0, ?_⟩
      intro p hp
      change (f p - c) * g p = 0
      rcases Finset.mem_insert.mp hp with h | h
      · rw [h, sub_self, zero_mul]
      · rw [hz p h, mul_zero]
  intro hfin
  obtain ⟨g, _, hg, hz⟩ := avoid hfin.toFinset
  exact hg (funext fun p => hz p (hfin.mem_toFinset.mpr (Set.mem_range_self p)))

theorem stabilizer_one (V : Set (Point 1)) (hir : Irred V) (ha : AddFree V) :
    AlgebraicIndependent ℂ
      (fun (_ : Fin 1) (p : V) => addForm (fun _ : Fin 1 => (1 : ℤ)) p.val.1) := by
  let f := fun p : V => addForm (fun _ : Fin 1 => (1 : ℤ)) p.val.1
  have hrow : (fun _ : Fin 1 => (1 : ℤ)) ≠ 0 :=
    fun he => one_ne_zero (congrFun he 0 : (1 : ℤ) = 0)
  have hi := regular_infinite_range V hir f (addForm_mem_coord V _) (ha _ hrow)
  apply algebraicIndependent_unique_type_iff.mpr
  change Transcendental ℂ f
  apply transcendental_iff.mpr
  intro P hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine hi.mono ?_
  rintro _ ⟨p, rfl⟩
  change Polynomial.eval (f p) P = 0
  have he := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : V => ℂ) p) f P
  rw [hP, map_zero] at he
  exact he

end Q475
