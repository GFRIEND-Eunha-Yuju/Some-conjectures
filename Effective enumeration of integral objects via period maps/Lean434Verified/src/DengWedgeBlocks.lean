import DengArcSheet

/-! # Expanding a kernel form into blocks of ordinary inputs

Each of the `d` exterior inputs is evaluated on its own `r` vectors.
Pure wedges span each stalk, even when the sheaf is not locally free.
-/

noncomputable section
open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active.Deng

variable {X : Scheme.{0}}

section
variable {E : ModSh.{0,0,0} X.𝒪} {T : X.Line} {r d : ℕ}

private def blockIndex (r d : ℕ) : (Σ _ : Fin d, Fin r) ≃ Fin (r * d) :=
  (Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm d r)))

/-- Compose with the universal wedge in each block, then flatten the slots. -/
def wedgeBlocks (φ : Higgs.KernelForm E r d T) :
    ModSh.Multi (fun _ : Fin (r * d) => E) T.toMod where
  stalk x := ((φ x).compMultilinearMap (β := fun _ => Fin r) (N := fun _ _ => E x)
    (fun _ => (E.wedgeSh r x).toMultilinearMap)).domDomCongr (blockIndex r d)
  good _ _ hs := φ.good (fun i => (E.wedgeSh r).good (fun j => hs (blockIndex r d ⟨i, j⟩)))

/-- Vanishing can be tested on independent choices of pure wedges in all slots. -/
theorem wedgeBlocks_eq_zero_iff (φ : Higgs.KernelForm E r d T) (x : X) :
    wedgeBlocks φ x = 0 ↔ φ x = 0 := by
  constructor
  · intro h
    refine MultilinearMap.ext_of_span_eq_top (γ := fun _ => Fin r → E x)
      (g := fun {_} v => E.wedgeSh r x v) (fun _ => Wedge.wedge_span (X.𝒪 x) (E x) r) ?_
    intro v
    let e := blockIndex r d
    let u : (Σ _ : Fin d, Fin r) → E x := fun k => v k.1 k.2
    have hv := DFunLike.congr_fun h (u ∘ e.symm)
    change φ x (fun i => E.wedgeSh r x (fun j => u (e.symm (e ⟨i, j⟩)))) = 0 at hv
    simp only [Equiv.symm_apply_apply] at hv
    exact hv
  · intro h
    apply MultilinearMap.ext
    intro v
    change φ x (fun i => E.wedgeSh r x (fun j => v (blockIndex r d ⟨i, j⟩))) = 0
    rw [h]
    rfl

end

variable [IsIntegral X] {E : ModSh.{0,0,0} X.𝒪} {T : X.Line} {r d : ℕ}

/-- A generically nonzero kernel form yields a generically nonzero ordinary form. -/
theorem multi_of_kernelForm (φ : Higgs.KernelForm E r d T)
    (hφ : φ (genericPoint X) ≠ 0) :
    ∃ ψ : ModSh.Multi (fun _ : Fin (r * d) => E) T.toMod, ψ (genericPoint X) ≠ 0 :=
  ⟨wedgeBlocks φ, mt (wedgeBlocks_eq_zero_iff φ _).mp hφ⟩

#print axioms wedgeBlocks_eq_zero_iff
#print axioms multi_of_kernelForm

end Positive.Active.Deng
end
