import Q476.GeomGenericTransfer

namespace Q476.GenericBlock
open MvPolynomial GeomChartField GeomGenericTransfer

variable {L E T σ τ : Type*} [Field L] [Field E] [Algebra L E]

theorem test (x : τ → T → L) (i : σ → τ) (p : MvPolynomial σ L) :
    aeval (fun j => coord x (i j)) p = 0 ↔ ∀ z, eval (fun j => x (i j) z) p = 0 := by
  constructor
  · intro h z
    exact (apply_block x i p z).symm.trans (congrArg (fun b : B x => b.val z) h)
  · intro h
    exact Subtype.ext (funext fun z => (apply_block x i p z).trans (h z))

theorem transfer (x : τ → T → L) [IsDomain (B x)] (i u : σ → τ) (f : σ → E) (w : σ → E)
    (source : ∀ p : MvPolynomial σ L,
      aeval f p = 0 ↔ ∀ z, eval (fun j => x (i j) z) p = 0)
    (rep : ∀ j, ∃ p q : MvPolynomial σ L, aeval f q ≠ 0 ∧
      (∀ z, eval (fun s => x (i s) z) p = eval (fun s => x (i s) z) q * x (u j) z) ∧
      aeval f p = aeval f q * w j)
    (p : MvPolynomial σ L) :
    aeval w p = 0 ↔ ∀ z, eval (fun j => x (u j) z) p = 0 := by
  have rel (a : MvPolynomial σ L) :
      aeval f a = 0 ↔ aeval (fun j => coord x (i j)) a = 0 := by
    rw [source a]
    constructor
    · intro h
      exact Subtype.ext (funext fun z => (apply_block x i a z).trans (h z))
    · intro h z
      exact (apply_block x i a z).symm.trans (congrArg (fun b : B x => b.val z) h)
  rw [← test x u p]
  refine GeomGenericFractions.extend (fun j => coord x (i j)) f rel (fun j => coord x (u j)) w ?_ p
  intro j
  obtain ⟨a,b,hb,hab,hw⟩ := rep j
  refine ⟨a,b,hb,Subtype.ext (funext fun z => ?_),hw⟩
  change (aeval (fun j => coord x (i j)) a).val z =
    (aeval (fun j => coord x (i j)) b).val z * x (u j) z
  rw [apply_block x i a z, apply_block x i b z, hab z]

end Q476.GenericBlock
