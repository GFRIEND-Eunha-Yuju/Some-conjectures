import Q474.Counter.EffectivePatches
import Q474.Counter.ClosedGraph

/-! Pass from computed denominators to the literal contact predicate of
the solver. No choice of a projective patch is required in the input. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.EffectiveVojta.HomogContact
open scoped Classical NumberField
namespace Q474.Counter

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X} {n : ℕ}

theorem normalized_rep (c : Homogeneous π D) (v : FinPlace L) (x : X.pt L) :
    ∃ (j : Fin c.embedding.n) (w : Fin c.embedding.n → L),
      c.embedding.Rep x w ∧ Primitive (v.valuation L) w ∧ w j = 1 := by
  obtain ⟨u,hu,hprim⟩ := exists_primitive_rep (v.valuation L) c.embedding x
  obtain ⟨j,hj⟩ := hprim.2
  have hn : u j ≠ 0 := by
    intro he
    rw [he,map_zero] at hj
    exact zero_ne_one hj
  refine ⟨j, fun i => (u j)⁻¹ * u i, hu.unit_smul (Units.mk0 _ (inv_ne_zero hn)),
    ⟨?_,⟨j,?_⟩⟩,inv_mul_cancel₀ hn⟩
  · intro i
    rw [map_mul,map_inv₀,hj,inv_one,one_mul]
    exact hprim.1 i
  · change v.valuation L ((u j)⁻¹ * u j) = 1
    rw [inv_mul_cancel₀ hn,map_one]

theorem hit_of_coordinates_zero {F : Type} [Field F] (c : Homogeneous π D) (x : X.pt F)
    (w : Fin c.embedding.n → F) (hw : c.embedding.Rep x w)
    (hz : ∀ q ∈ c.equations, q.eval₂ (π.pt x).toRingHom w = 0) : x.support ∈ D := by
  have hc : c.embedding.HasCoordinates x w := by
    apply coordinates_of_rep
    exact hw
  exact (c.cuts.2 x w hc).mpr hz

theorem contact_of_patchBound (c : Homogeneous π D)
    {ps : Fin c.embedding.n → List (MvPolynomial (Fin n ⊕ Fin c.embedding.n) K)}
    {f : MvPolynomial (Fin n) K} {P : ℕ} (hP : PatchBound P ps c.equations f)
    (v : FinPlace L) (hv : v.valuation L (P : L) = 1) (e : K →+* L)
    (t : Fin n → L) (ht : ∀ i, v.valuation L (t i) ≤ 1)
    (x : X.pt L) (hx : (π.pt x).toRingHom = e)
    (hp : ∀ j w, c.embedding.Rep x w → w j = 1 →
      ∀ p ∈ ps j, p.eval₂ e (Sum.elim t w) = 0)
    (hit : c.hit x v) : v.valuation L (f.eval₂ e t) < 1 := by
  obtain ⟨j,w,hw,hprim,hj⟩ := normalized_rep c v x
  obtain ⟨hi,hr⟩ := (hP.2 j).2 L e v hv
  refine hr t w ht hprim.1 hj (hp j w hw hj) ?_
  intro q hq
  rw [← hx]
  apply equation_of_contact hit hw hprim hq
  rw [hx]
  exact hi q hq

end Q474.Counter
