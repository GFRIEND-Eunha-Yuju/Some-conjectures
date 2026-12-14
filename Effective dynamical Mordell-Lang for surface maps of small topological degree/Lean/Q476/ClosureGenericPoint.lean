import Q476.ClosureFunctionField
import Q476.GeomGenericCone
import Q476.AlgoReturnGeometry

/-! Polynomial vanishing at a normalized generic point agrees with
vanishing at all but finitely many points of the curve. -/
namespace Q476.Algo.ReturnGeometry

open MvPolynomial Filter TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {L : Type u} [Field L] [DecidableEq L] {d : ℕ}

omit [DecidableEq L] in
private theorem eventually_ne (U : Set (NormalPoint L d)) [IrreducibleSpace U]
    [NoetherianSpace U] (dim : topologicalKrullDim U ≤ 1)
    {n : ℕ} {q : MvPolynomial (Fin d) L} (hq : q.IsHomogeneous n)
    (nonzero : ¬ ∀ z ∈ U, eval z.val q = 0) :
    ∀ᶠ z : U in cofinite, eval z.val.val q ≠ 0 := by
  let W := {z : U | eval z.val.val q = 0}
  have closed : IsClosed W := (isClosed_homogeneous_zero hq).preimage continuous_subtype_val
  have proper : W ≠ Set.univ := by
    intro h
    apply nonzero
    intro z hz
    change (⟨z,hz⟩ : U) ∈ W
    rw [h]
    trivial
  apply (CurveNormalization.finite_of_proper_closed dim closed proper).subset
  exact fun _ h => Classical.byContradiction h

private theorem eventually_generic {E : Type u} [Field E] [Algebra L E]
    (U : Set (NormalPoint L d)) [IrreducibleSpace U] [NoetherianSpace U]
    (dim : topologicalKrullDim U ≤ 1) (i : Fin d)
    (least : IsLeast {j : Fin d | ∃ z ∈ U, z.val j ≠ 0} i)
    (a : Fin d → E)
    (generic : ∀ p : MvPolynomial (Fin d) L, aeval a p = 0 ↔
      ∀ z ∈ U, z.val i = 1 → eval z.val p = 0)
    (p : MvPolynomial (Fin d) L) :
    ∀ᶠ z : U in cofinite, (aeval a p = 0 ↔ eval z.val.val p = 0) := by
  have unit : ∀ᶠ z : U in cofinite, z.val.val i = 1 := by
    have h : ¬ ∀ z ∈ U, eval z.val (X i) = 0 := by
      obtain ⟨z,hz,hn⟩ := least.1
      intro hall
      exact hn (by simpa only [eval_X] using hall z hz)
    filter_upwards [eventually_ne U dim (isHomogeneous_X L i) h] with z hn
    rw [eval_X] at hn
    exact (GeomLegalChart.one_iff_ne_zero least z.val z.property).mpr hn
  by_cases hp : aeval a p = 0
  · filter_upwards [unit] with z hz
    exact ⟨fun _ => (generic p).mp hp z.val z.property hz, fun _ => hp⟩
  obtain ⟨n,q,hq,eq⟩ := GeomGenericSource.unit_form i p
  have nonzero : ¬ ∀ z ∈ U, eval z.val q = 0 := by
    intro hall
    exact hp ((generic p).mpr fun z hz hu => (eq _ hu).symm.trans (hall z hz))
  filter_upwards [unit, eventually_ne U dim hq nonzero] with z hu hn
  exact ⟨fun h => (hp h).elim, fun h => (hn ((eq _ hu).trans h)).elim⟩

theorem genericPoint [IsAlgClosed L] [CharZero L]
    {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {j r : ℕ} {S : Set (NormalPoint L d)} (g : ReturnGeometry C H charts j r S) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra L E) (a : Fin d → E),
      Algebra.EssFiniteType L E ∧ AlgebraicCurve.IsCurveOver L E ∧
      IntermediateField.adjoin L (Set.range a) = ⊤ ∧
      ∀ p : MvPolynomial (Fin d) L,
        ∀ᶠ z : {x : NormalPoint L d // DNF.Holds C x.val} in cofinite,
          (aeval a p = 0 ↔ eval z.val.val p = 0) := by
  let U := {x : NormalPoint L d | DNF.Holds C x.val}
  let : IrreducibleSpace U := g.irreducible
  let : NoetherianSpace U := NoetherianSpace.set U
  have ne : {k : Fin d | ∃ z ∈ U, z.val k ≠ 0}.Nonempty := by
    obtain ⟨x,_,_,_,hx,_⟩ := g.distinct
    obtain ⟨k,hk,_⟩ := x.property
    exact ⟨k,x,hx,hk.trans_ne one_ne_zero⟩
  classical
  let indices := {k : Fin d | ∃ z ∈ U, z.val k ≠ 0}
  have hn : indices.toFinset.Nonempty := by
    obtain ⟨k,hk⟩ := ne
    exact ⟨k, Set.mem_toFinset.mpr hk⟩
  let i := indices.toFinset.min' hn
  have least : IsLeast indices i :=
    ⟨Set.mem_toFinset.mp (Finset.min'_mem _ hn),
      fun k hk => Finset.min'_le _ k (Set.mem_toFinset.mpr hk)⟩
  obtain ⟨J,prime,hom,tr,eq⟩ := g.cone
  letI : J.IsPrime := prime
  have hn := GeomGenericCone.x_ne_zero_on J U eq i least
  obtain ⟨ess,curve⟩ := ratio_curve J hom i hn tr
  exact ⟨GeomGenericCone.E J i, inferInstance, inferInstance, GeomGenericCone.f J i,
    ess, curve, GeomGenericCone.generates J i,
    eventually_generic U g.dim i least (GeomGenericCone.f J i)
      (GeomGenericCone.source_on J U hom eq i least)⟩

end Q476.Algo.ReturnGeometry
