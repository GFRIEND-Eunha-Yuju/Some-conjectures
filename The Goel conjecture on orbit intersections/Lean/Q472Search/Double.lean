import Q472Search.Uniform
import Q472.Enumeration
import Q472.FullMatch
import Q472.FieldModel.Cross
import Q472.Residual.FieldReaders
import Q472.Residual.Square
import Q472.Arithmetic.Discriminant
import Q472.Lattice.TraceModel

namespace Q472.Double

open Q472.FieldModel Q472.Spectrum Q472.Enumeration
open Q472.Arithmetic.Readout Q472.Spectral

set_option maxHeartbeats 2000000

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)
    {U V : Module.End (FieldModel.Spectrum.Scalars A B) (Fin d → FieldModel.Spectrum.Scalars A B)}
    {x y : Fin d → FieldModel.Spectrum.Scalars A B} {M r k N s t : ℕ}
    (D : Branch.Data U x M r k) (E : Branch.Data V y N s t)
    (T S : Matrix (Fin d) (Fin d) (FieldModel.Spectrum.Scalars A B))
    (hT : T.toLin' = U ^ M) (hS : S.toLin' = V ^ N)

def plan (limit : ℕ) : Decision.Solver.Plan :=
  Exponential.makePlan (Lattice.TraceModel.roots A B) (Lattice.TraceModel.covers A B)
    (items ↥D.s) (permutations ↥D.s ↥E.s) D.base E.base (Cross.ratio D T hT E S)
    (FullMatch.scaled (Cross.ratio D T hT E S) (Cross.vector D T))
    (Cross.vector E S) (Residual.FieldReaders.fs A B) limit

def limit (height : ℕ) : ℕ :=
  let F := Arithmetic.Frame.standard A B
  Residual.Square.bound F (items (Fin d)) (items ↥D.s) (items ↥E.s) D.base E.base
    (Cross.cross D T hT E S) (fun i j => Cross.cross E S hS D T j i)
    (Cross.coord D T) (Cross.coord E S) F.n height

theorem valid (σ : FieldModel.Spectrum.Scalars A B →+* ℂ)
    (i : ↥D.s) (j : ↥E.s) (hi : i.val ≠ 1) (hj : j.val ≠ 1)
    (hl : Branch.Separated D.s) (hr : Branch.Separated E.s)
    (height : ℕ)
    (hh : Q472Search.envelope (Fintype.card (↥D.s ⊕ ↥E.s))
      (Arithmetic.Frame.standard A B).n
      (Arithmetic.Discriminant.bound (Arithmetic.Frame.standard A B)) ≤ height)
    (test : ℕ → ℕ → Bool)
    (htest : ∀ n m, test n m = true ↔
      (∑ l, term (roots σ D.base) (D.vector σ) n l) =
        ∑ l, term (roots σ E.base) (E.vector σ) m l) :
    Decision.Solver.Valid test
      (plan A B D E T S hT (limit A B D E T S hT hS height)) := by
  let F := Arithmetic.Frame.standard A B
  let p := fun u v => Lists.poly (Cross.cross D T hT E S u v)
  let q := fun u v => Lists.poly (Cross.cross E S hS D T v u)
  have ha := D.base_infinite hl i hi
  have hb := E.base_infinite hr j hj
  have hs := D.ratio_infinite hl
  have ht := E.ratio_infinite hr
  have hc : Cross.ratio D T hT E S = fun u v => (p u v).eval 0 :=
    funext (fun u => funext (Cross.ratio_spec D T hT E S u))
  unfold plan
  rw [hc]
  refine FullMatch.valid (items (Fin d)) mem_items σ D.base E.base i j ha hb hs ht
    (D.vector σ) (E.vector σ) (Cross.reader D T hT σ) (Cross.reader E S hS σ)
    (Cross.normalized D T hT σ) (Cross.normalized E S hS σ)
    (Cross.off_diagonal D T hT σ) (Cross.off_diagonal E S hS σ)
    p q (Cross.cross_eval D T hT E S hS σ)
    (fun u v => Cross.cross_eval E S hS D T hT σ v u)
    D.poly E.poly (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (H := (height : ℝ)) (Nat.cast_nonneg _) ?_
    (Lattice.TraceModel.data A B) (items ↥D.s) (permutations ↥D.s ↥E.s)
    mem_items mem_permutations (Cross.vector D T) (Cross.vector E S)
    (Cross.vector_eval D T hT σ) (Cross.vector_eval E S hS σ)
    (Residual.FieldReaders.fs A B) (Residual.FieldReaders.hfs A B _ _ _)
    (limit A B D E T S hT hS height) ?_ test htest
  · intro z b h
    exact (Q472Search.uniform_block F.degree.le (Arithmetic.Discriminant.discr_le F)
      z b (Finset.card_le_univ b) h).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
          (add_nonneg zero_le_one (Q472Search.count_nonneg z b)))
  · simpa only [limit, F, p, q, Cross.coord_spec D T hT, Cross.coord_spec E S hS] using
      Residual.Square.bound_le F (items (Fin d)) (items ↥D.s) (items ↥E.s)
        D.base E.base (Cross.cross D T hT E S) (fun u v => Cross.cross E S hS D T v u)
        (Cross.coord D T) (Cross.coord E S) F.n height σ mem_items mem_items i j ha hb hs ht
        F.degree.le (le_refl (height : ℝ))

end Q472.Double

#print axioms Q472.Double.valid
