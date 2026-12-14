import Q473.PrimeBridge.TorusDatum

/-! The common torus comparison also determines the lattice rank and
detects equality of geometric endomorphisms. -/
namespace Q473.PrimeBridge

open Q473.Main Q473.ModelBridge

variable {g d : ℕ} {i : Member g d} {H : Type} [AddCommGroup H]
    {ρ : MemberOrder i →+* Module.End ℤ H}

theorem TorusAction.faithful (data : TorusAction i ρ) : Function.Injective ρ := by
  intro x y h
  have heq : matrixAction ρ data.basis x = matrixAction ρ data.basis y :=
    congrArg (fun f : Module.End ℤ H => LinearMap.toMatrix'
      (data.basis.toLinearMap.comp (f.comp data.basis.symm.toLinearMap))) h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro z
  apply i.variety.toComplex_injective data.embedding
  apply data.torus.injective
  funext a
  refine (data.action x z a).trans (Eq.trans ?_ (data.action y z a).symm)
  exact congrArg (fun M : Matrix (Fin (2*i.variety.dim)) (Fin (2*i.variety.dim)) ℤ =>
    ∑ b, M a b • data.torus (i.variety.toComplex data.embedding z) b) heq

theorem TorusAction.rank (data : TorusAction i ρ) : Module.finrank ℤ H = 2*g := by
  rw [data.basis.finrank_eq, Module.finrank_pi, Fintype.card_fin, i.dimension]

theorem TorusAction.lattice (data : TorusAction i ρ) :
    Module.Free ℤ H ∧ Module.Finite ℤ H := by
  let b := (Pi.basisFun ℤ (Fin (2*i.variety.dim))).map data.basis.symm
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

end Q473.PrimeBridge
