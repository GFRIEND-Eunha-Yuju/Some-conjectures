import PositiveFiniteWitness
namespace Q478.External
set_option maxHeartbeats 2500000

theorem normalization_witness (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R B] [Algebra A B] [Module.Finite R B]
    [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B] :
    ∃ (n m : ℕ) (v : Bool → Fin n → B) (L : Fin m → B)
      (C : Bool → Fin n → Fin m → Fin m → R),
      ∀ (D : Type) [CommRing D] [IsDomain D] (φ : B →+* D),
        (fun a => φ (L a)) ≠ 0 ∧
        (∀ s j a, φ (v s j) * φ (L a) =
          ∑ b, φ (algebraMap R B (C s j a b)) * φ (L b)) ∧
        (∑ i, φ (v true i) * φ (v false i) = 1) ∧
        ∀ ψ : B →+* D, φ.comp (algebraMap A B) = ψ.comp (algebraMap A B) →
          φ ≠ ψ → ∑ i, φ (v true i) * ψ (v false i) = 0 := by
  obtain ⟨n,a,b,h⟩ := positive_diagonal A B
  obtain ⟨m,L,_,hm,hn⟩ := positive_finite_matrix R B
  let v := fun s : Bool => if s then a else b
  choose C hc using fun s j => hm (v s j)
  refine ⟨n,m,v,L,C,?_⟩
  intro D _ _ φ
  letI := (φ.comp (algebraMap A B)).toAlgebra
  let f : B →ₐ[A] D := { φ with commutes' := fun _ => rfl }
  refine ⟨hn D φ,?_,(h D f f).1 rfl,?_⟩
  · intro s j l
    rw [← map_mul, hc, map_sum]
    simp only [Algebra.smul_def, map_mul]
  intro ψ he hne
  let g : B →ₐ[A] D := { ψ with commutes' := fun x => DFunLike.congr_fun he.symm x }
  exact (h D f g).2 (fun hfg => hne (congrArg AlgHom.toRingHom hfg))

#print axioms normalization_witness
end Q478.External
