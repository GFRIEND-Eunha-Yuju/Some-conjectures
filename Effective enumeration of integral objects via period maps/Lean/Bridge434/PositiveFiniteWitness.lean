import PositiveDiagonal
import PositiveFiniteMatrix
namespace Q478.External
set_option maxHeartbeats 3000000

theorem finite_witness (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] :
    ∃ (n m : ℕ) (v : Bool → Fin n → S) (L : Fin m → S)
      (C : Bool → Fin n → Fin m → Fin m → R),
      ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra R D] (φ : S →ₐ[R] D),
        (fun a => φ (L a)) ≠ 0 ∧
        (∀ s j a, φ (v s j) * φ (L a) =
          ∑ b, algebraMap R D (C s j a b) * φ (L b)) ∧
        (∑ i, φ (v true i) * φ (v false i) = 1) ∧
        ∀ ψ : S →ₐ[R] D, φ ≠ ψ → ∑ i, φ (v true i) * ψ (v false i) = 0 := by
  obtain ⟨n,a,b,h⟩ := positive_diagonal R S
  obtain ⟨m,L,_,hm,hn⟩ := positive_finite_matrix R S
  let v := fun s : Bool => if s then a else b
  choose C hc using fun s j => hm (v s j)
  refine ⟨n,m,v,L,C,?_⟩
  intro D _ _ _ φ
  refine ⟨hn D φ.toRingHom,?_,(h D φ φ).1 rfl,fun ψ => (h D φ ψ).2⟩
  intro s j l
  rw [← map_mul, hc, map_sum]
  simp only [Algebra.smul_def, map_mul, AlgHom.commutes]

#print axioms finite_witness
end Q478.External
