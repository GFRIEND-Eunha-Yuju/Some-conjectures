import PositiveExcluded
import PositiveProjectedCode

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def outsideCode (α : qbar) (r : ℕ) (q : EqProjective) (p : Poly) :
    Projected.Code qbar (Fin r) :=
  ⟨1, (∏ i : Fin r, (X (Sum.inl i) - 1)) ::
    (rename Sum.inl (p.val α r) * X (Sum.inr (0 : Fin 1)) - 1) ::
    q.2.map (fun t => rename Sum.inl (t.val α r))⟩

@[effect] theorem can_outsidePoly :
    Can (INPUT α : qbar, INPUT r : ℕ, INPUT p : Poly, getE (p.val α r)) := by
  letI := Q478.External.enum_algebraic
  unfold Poly.val Coeff.eval
  eff

@[effect] theorem can_outsideCode :
    Can (INPUT α : qbar, INPUT r : ℕ, INPUT q : EqProjective, INPUT p : Poly,
      getE (outsideCode α r q p)) := by
  letI := Q478.External.enum_algebraic
  unfold outsideCode
  eff

private theorem outside_eval {r : ℕ} (α : qbar) (p : Poly)
    (y : Fin r → qbar) (z : Fin 1 → qbar) :
    aeval (Sum.elim y z) (rename Sum.inl (p.val α r)) = p.eval α (List.ofFn y) := by
  rw [aeval_rename]
  change aeval y (p.val α r) = p.eval (algebraMap qbar qbar α) (List.ofFn y)
  rw [Poly.eval_ofFn]

private theorem outside_prod {r : ℕ} (y : Fin r → qbar) (z : Fin 1 → qbar) :
    aeval (Sum.elim y z)
      (∏ i : Fin r, (X (Sum.inl i) - 1 : MvPolynomial (Fin r ⊕ Fin 1) qbar)) = 0 ↔
      ∃ i, y i = 1 := by
  simp only [map_prod, map_sub, map_one, aeval_X, Sum.elim_inl]
  constructor
  · intro h
    by_contra hn
    refine (Finset.prod_ne_zero_iff.mpr ?_) h
    intro i _
    exact sub_ne_zero.mpr (fun hi => hn ⟨i,hi⟩)
  · rintro ⟨i,hi⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact sub_eq_zero.mpr hi

theorem outsideCode_iff {r : ℕ} (α : qbar) (q : EqProjective) (p : Poly)
    (y : Fin r → qbar) :
    (Projected.decode (outsideCode α r q p)).Holds (RingHom.id qbar) y ↔ Outside α q p y := by
  rw [← Projected.formula_iff]
  simp only [Projected.formula, outsideCode, List.forall_mem_cons, List.forall_mem_map,
    outside_prod, map_sub, map_mul, map_one, aeval_X, Sum.elim_inr, outside_eval, sub_eq_zero,
    Outside]
  constructor
  · rintro ⟨z,hy,hp,hq⟩
    exact ⟨hy,hq,fun h => by rw [h, zero_mul] at hp; exact zero_ne_one hp⟩
  · rintro ⟨hy,hq,hp⟩
    exact ⟨fun _ => (p.eval α (List.ofFn y))⁻¹, hy, mul_inv_cancel₀ hp, hq⟩

#print axioms can_outsideCode
#print axioms outsideCode_iff
end
end Positive

