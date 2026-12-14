import Mathlib
import Q476.GeomFreeCells

/-!
# Free coordinates for a curve with three projective factors

The three degree markers and the curve function field have total
transcendence degree four. This bounds the number of freely varying
exponents in a cell by four.
-/

namespace Q476.GeomFreeCurve

open MvPolynomial GeomCells GeomPivotBasis

variable {K E σ ι : Type*} [Field K] [Field E] [Algebra K E]

theorem trdeg_three (hE : Algebra.trdeg K E = 1) :
    Algebra.trdeg K (MvPolynomial (Fin 3) E) = 4 := by
  rw [← trdeg_add_eq (A := MvPolynomial (Fin 3) E) K E, hE,
    MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast]
  norm_num

theorem card_le_four [Fintype ι] (hE : Algebra.trdeg K E = 1)
    {x : ι → MvPolynomial (Fin 3) E} (h : AlgebraicIndependent K x) :
    Fintype.card ι ≤ 4 := by
  have hc := h.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, trdeg_three hE, Cardinal.lift_ofNat] at hc
  exact_mod_cast hc

theorem free_card_le_four_of_block_degree [Fintype σ] (hE : Algebra.trdeg K E = 1)
    (m : MonomialOrder σ) (block : σ → Fin 3) (f : σ → E)
    (deg : (σ →₀ ℕ) →+ (Fin 3 → ℕ)) (hdeg : ∀ d, deg d = GeomBlocks.degree block d)
    (A : Finset (σ → ℕ))
    (hA : ∀ d, standard K m.toSyn deg (fun v : σ →₀ ℕ => v.prod fun i n => f i ^ n) d ↔
      Standard A d)
    (M : ℕ) (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : Cell A M) :
    Fintype.card (Free c.val) ≤ 4 := by
  have hmarker (a b : σ →₀ ℕ) (hab : a.mapDomain block = b.mapDomain block) :
      deg a = deg b := by
    rw [hdeg a, hdeg b]
    funext j
    rw [← GeomFreeCells.mapDomain_eq_degree, ← GeomFreeCells.mapDomain_eq_degree, hab]
  refine card_le_four hE (GeomFree.independent_of_monomials
    (fun i : Free c.val => C (f i.val) * X (block i.val)) ?_)
  refine GeomFree.independent_of_standard
    (fun i => C (f i) * X (block i))
    (standard K m.toSyn deg
      (fun v : σ →₀ ℕ => v.prod fun i n => (C (f i) * X (block i)) ^ n))
    (Function.Embedding.subtype (fun i => (c.val i).val = M)) ?_
    (GeomFreeIndependent.indep_marked_of_degree K m block f deg hmarker).linearIndependent
  intro d
  exact GeomFreeCells.standard_marked m block f deg _
    ((hA _).mpr (standard_embDomain A M hM c d))

end Q476.GeomFreeCurve
