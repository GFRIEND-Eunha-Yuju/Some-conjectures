import Q475.Variety
noncomputable section
open Filter
namespace Q475
variable {n : ℕ} (V : Set (Point n)) (Λ : AddSubgroup (Fin n → ℂ)) (U : Ultrafilter (Hits V Λ))
def genericEval : (V → ℂ) →ₐ[ℂ] Ultra U where
  toFun f := germHom U (fun a => f (hit V Λ a))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
def expColumn (i : Fin n) : Ultra U :=
  germHom U (fun a => Complex.exp (a.val i))
theorem dim_to_algebraic (hd : DimLE V n) (ha : AlgebraicIndependent ℂ (expColumn V Λ U)) (i : Fin n) :
    IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (expColumn V Λ U))) (germHom U (fun a => a.val i)) := by
  let f : Option (Fin n) → V → ℂ :=
    fun o => o.elim (fun p : V => p.val.1 i) (fun j p => p.val.2 j)
  have hf (o) : f o ∈ coord V := by
    apply Algebra.subset_adjoin
    cases o with
    | none => exact Or.inl (Or.inl ⟨i,rfl⟩)
    | some j => exact Or.inl (Or.inr ⟨j,rfl⟩)
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra h
  apply hd f hf
  apply AlgebraicIndependent.of_comp (genericEval V Λ U)
  have he : (genericEval V Λ U) ∘ f =
      fun o : Option (Fin n) => o.elim (germHom U (fun a => a.val i)) (expColumn V Λ U) := by
    funext o
    cases o <;> rfl
  rw [he]
  exact (ha.option_iff_transcendental _).mpr h
theorem generic_free (hfree : MultFree V)
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0)
    (v : Fin n → ℤ) (hv : v ≠ 0) (c : ℂ) :
    (∏ i, expColumn V Λ U i ^ v i) ≠ algebraMap ℂ (Ultra U) c := by
  let f : V → ℂ := fun p => character v p.val.2
  have hf : f ∈ coord V := Algebra.subset_adjoin (Or.inr ⟨v,rfl⟩)
  have hne : f - algebraMap ℂ (V → ℂ) c ≠ 0 := by
    obtain ⟨p,hp⟩ := hfree v hv c
    exact fun e => hp (congrFun (sub_eq_zero.mp e) p)
  have h := hU _ ((coord V).sub_mem hf ((coord V).algebraMap_mem c)) hne
  have hp : (∏ i, expColumn V Λ U i ^ v i) =
      germHom U (fun a => f (hit V Λ a)) := by
    have hh (i : Fin n) : expColumn V Λ U i ^ v i =
        germHom U (fun a => Complex.exp (a.val i) ^ v i) := rfl
    simp only [hh, ← map_prod]
    apply congrArg (germHom U)
    funext a
    simp only [Finset.prod_apply, f, hit, character, graph]
  rw [hp, ← germHom_const, ne_eq, germHom_eq]
  intro he
  obtain ⟨a,ha,hb⟩ := (h.and he).exists
  exact ha (sub_eq_zero.mpr hb)
end Q475
