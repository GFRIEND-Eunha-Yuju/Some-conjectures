import Q472.Residual.Vector

/-!
Two vector polynomials use only finitely many coordinates, even when their
ambient rational vector space is infinite-dimensional. The list below depends
on their coefficients alone. The executable scalar tests take readers as input.
-/

namespace Q472.Residual.Coordinates

variable {V : Type*} [AddCommGroup V]

private theorem eval_zero_of_coefficients (f : V →+ ℚ) (p : List V) (n : ℤ)
    (h : ∀ v ∈ p, f v = 0) : f (Vector.eval p n) = 0 := by
  induction p with
  | nil => simp [Vector.eval]
  | cons v vs ih =>
    have hv : f v = 0 := h v (by simp)
    have hvs : f (Vector.eval vs n) = 0 :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [Vector.eval, map_zsmul, hv, hvs]

variable [moduleV : Module ℚ V]

private theorem basis_readers {ι : Type*} (b : Module.Basis ι ℚ V) (p q : List V) :
    ∃ fs : List (V →+ ℚ), ∀ n m : ℤ,
      (∀ f ∈ fs, f (Vector.eval p n) = f (Vector.eval q m)) ↔
        Vector.eval p n = Vector.eval q m := by
  classical
  let s := (p ++ q).toFinset.biUnion fun v => (b.repr v).support
  let reader (i : ι) : V →+ ℚ :=
    { toFun := fun v => b.repr v i
      map_zero' := by simp
      map_add' := by intro x y; simp }
  refine ⟨s.toList.map reader, ?_⟩
  intro n m
  constructor
  · intro h
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    change reader i (Vector.eval p n) = reader i (Vector.eval q m)
    by_cases hi : i ∈ s
    · exact h (reader i) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
    have hz : ∀ v ∈ p ++ q, reader i v = 0 := by
      intro v hv
      change b.repr v i = 0
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr
        ⟨v, List.mem_toFinset.mpr hv, Finsupp.mem_support_iff.mpr hne⟩)
    exact (eval_zero_of_coefficients (reader i) p n
      (fun v hv => hz v (List.mem_append.mpr (Or.inl hv)))).trans
        (eval_zero_of_coefficients (reader i) q m
          (fun v hv => hz v (List.mem_append.mpr (Or.inr hv)))).symm
  · intro h f _
    exact congrArg f h

include moduleV in
theorem exists_readers (p q : List V) :
    ∃ fs : List (V →+ ℚ), ∀ n m : ℤ,
      (∀ f ∈ fs, f (Vector.eval p n) = f (Vector.eval q m)) ↔
        Vector.eval p n = Vector.eval q m :=
  basis_readers (Module.Free.chooseBasis ℚ V) p q

end Q472.Residual.Coordinates
