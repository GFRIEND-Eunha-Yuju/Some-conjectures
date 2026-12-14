import Q476.GeomPowerFamily
import Q476.GeomGaloisProjection
import Q476.GeomMasked
import Q476.GeomGaloisPaths

/-! After multiplying by branch separators, every cross equation is
valid throughout the geometric return graph. Project coefficients,
take powers, and interpolate at the remaining finite set of pairs. -/

namespace Q476.GeomPairFamily

open Algo Algo.VectorCert GeomInverse GeomCurveKernel GeomReturnGraph

variable {K L T : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosure K L] [Fintype T] {d Δ b : ℕ}

theorem family (C : T → Component d Δ b L)
    (S : Set (NormalPoint L d × NormalPoint L d))
    (isolated : Set (NormalPoint L d × NormalPoint L d)) (finite : isolated.Finite)
    (cover : ∀ x y, (x,y) ∈ S → (x,y) ∉ isolated →
      ∃ t z, (C t).x z = x.val ∧ (C t).y z = y.val)
    (sep : ∀ t, GeomMasked.Separated (C t) S)
    (stable : ∀ x y, (x,y) ∈ S → ∀ σ : L ≃ₐ[K] L,
      (mapNormal σ.toRingEquiv.toRingHom x, mapNormal σ.toRingEquiv.toRingHom y) ∈ S)
    (hb : 0 < b) (hΔ : 0 < Δ) :
    ∃ (m r : ℕ) (Q : Fin r → GeomArithmeticBridge.Vector K d 1),
      0 < m ∧
      (∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
        (Q i j) m ![slope d Δ b]) ∧
      ∀ x y, (x,y) ∈ S → ∃ i,
        WorksMv (fun j => MvPolynomial.map (algebraMap K L) (Q i j))
          ![x.val] y.val m 1 := by
  classical
  choose N hN using fun t => GeomMasked.component (C t) S (sep t) hb hΔ
  let m := Finset.univ.sup N + 1
  have large (t : T) : N t ≤ m :=
    (Finset.le_sup (f := N) (Finset.mem_univ t)).trans (Nat.le_succ _)
  choose P hd cross finiteZero using fun t => hN t m (large t)
  obtain ⟨s,Q,hQ,works⟩ := GeomGaloisProjection.family K P m 1 ![slope d Δ b] hd
  let bad := ⋃ t : T, (fun z => ((C t).x z, (C t).y z)) ''
    {z | vector (P t) ![(C t).x z] ((C t).y z) = 0}
  have hbad : bad.Finite := Set.finite_iUnion fun t =>
    (finiteZero t).image (fun z => ((C t).x z, (C t).y z))
  let coords := fun p : NormalPoint L d × NormalPoint L d => (p.1.val,p.2.val)
  have inj : Function.Injective coords := by
    intro p q he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  apply GeomPowerFamily.complete Q (Nat.succ_pos _) hQ S
    (isolated ∪ coords ⁻¹' bad) (finite.union (hbad.preimage inj.injOn))
  intro x y hxy outside
  obtain ⟨t,z,hx,hy⟩ := cover x y hxy (fun h => outside (Or.inl h))
  refine works t ![x.val] y.val ?_ ?_
  · intro vanishes
    apply outside
    right
    apply Set.mem_iUnion.mpr
    refine ⟨t,z,?_,Prod.ext hx hy⟩
    change vector (P t) ![(C t).x z] ((C t).y z) = 0
    rw [hx,hy]
    exact vanishes
  intro σ i j
  have eq : σ ∘ GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x.val] y.val =
      GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d)
        ![(mapNormal σ.toRingEquiv.toRingHom x).val] (mapNormal σ.toRingEquiv.toRingHom y).val := by
    funext a
    rcases a with ⟨u,v⟩ | v
    · fin_cases u
      rfl
    · rfl
  rw [eq]
  exact cross t _ _ (stable x y hxy σ) i j

end Q476.GeomPairFamily
