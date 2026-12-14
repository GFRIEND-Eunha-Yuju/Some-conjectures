import Q476.GeomGenericLift
import Q476.GeomGenericFractions

/-! Clearing denominators inside the coordinate ring. Its domain property
allows a denominator to vanish at some of the points. -/

namespace Q476.GeomGenericTransfer

open GeomChartField MvPolynomial

variable {L E T σ τ : Type*} [Field L] [Field E] [Algebra L E]

theorem apply_block (x : τ → T → L) (i : σ → τ) (p : MvPolynomial σ L) (z : T) :
    (aeval (fun j => coord x (i j)) p).val z =
      eval (fun j => x (i j) z) p := by
  have h : (aeval (fun j => coord x (i j)) p).val = aeval (fun j => x (i j)) p :=
    comp_aeval_apply (fun j => coord x (i j)) (B x).val p
  exact (congrFun h z).trans (GeomCoordinateDomain.aeval_apply (fun j => x (i j)) p z)

theorem transfer (x : τ → T → L) [IsDomain (B x)] (i : σ → τ) (f : σ → E) (w : τ → E)
    (source : ∀ p : MvPolynomial σ L,
      aeval f p = 0 ↔ ∀ z, eval (fun j => x (i j) z) p = 0)
    (rep : ∀ j, ∃ p q : MvPolynomial σ L, aeval f q ≠ 0 ∧
      (∀ z, eval (fun s => x (i s) z) p = eval (fun s => x (i s) z) q * x j z) ∧
      aeval f p = aeval f q * w j)
    (p : MvPolynomial τ L) :
    aeval w p = 0 ↔ ∀ z, eval (fun j => x j z) p = 0 := by
  have rel (a : MvPolynomial σ L) :
      aeval f a = 0 ↔ aeval (fun j => coord x (i j)) a = 0 := by
    rw [source a]
    constructor
    · intro h
      exact Subtype.ext (funext fun z => (apply_block x i a z).trans (h z))
    · intro h z
      exact (apply_block x i a z).symm.trans (congrArg (fun b : B x => b.val z) h)
  rw [← GeomGenericLift.aeval_eq_zero_iff x p]
  refine GeomGenericFractions.extend (fun j => coord x (i j)) f rel (coord x) w ?_ p
  intro j
  obtain ⟨a,b,hb,hab,hw⟩ := rep j
  refine ⟨a,b,hb,Subtype.ext (funext fun z => ?_),hw⟩
  change (aeval (fun j => coord x (i j)) a).val z =
    (aeval (fun j => coord x (i j)) b).val z * x j z
  rw [apply_block x i a z, apply_block x i b z, hab z]

end Q476.GeomGenericTransfer
