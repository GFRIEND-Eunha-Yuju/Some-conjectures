import PositiveProjectedScheme
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
namespace Positive
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem projected_open {F I : Type} [Field F] [Finite I] {X : Scheme.{0}}
    (π : X ⟶ Sp F) [LocallyOfFiniteType π] (U : X.Opens) (hu : IsCompact (U : Set X))
    (v : I → X.Raw) (hv : ∀ i, X.RegOn U (v i)) :
    ∃ P : Projected F I, ∀ x, P.Holds (RingHom.id _) x ↔
      ∃ y : X.pt F, π.pt y = Sp.pt (RingHom.id F) ∧ y.support ∈ U ∧
        ∀ i, y.eval (v i) = x i := by
  classical
  obtain ⟨s,hs⟩ := hu.elim_finite_subcover
    (fun P : {P : Patch π // P.U ≤ U} => (P.val.U : Set X))
    (fun P => P.val.U.isOpen) (by
      intro x hx
      obtain ⟨P,hP,hU⟩ := Patch.exists_mem_patch_le π (U := U) (x := x) hx
      exact Set.mem_iUnion.mpr ⟨⟨P,hU⟩,hP⟩)
  have localImage (c : {P : Patch π // P.U ≤ U}) := projected_patch c.val.chart v
    (fun i t ht => hv i t (c.property ht))
  choose Q hQ using localImage
  refine ⟨Projected.unions (s.toList.map Q), fun x => ?_⟩
  rw [Projected.holds_unions]
  constructor
  · rintro ⟨P,hP,hx⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hP
    obtain ⟨y,hy,hy',he⟩ := (hQ c x).mp hx
    exact ⟨y,hy,c.property hy',he⟩
  · rintro ⟨y,hy,hU,he⟩
    obtain ⟨c,hc,hc'⟩ := Set.mem_iUnion₂.mp (hs hU)
    exact ⟨Q c,List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩,
      (hQ c x).mpr ⟨y,hy,hc',he⟩⟩

#print axioms projected_open
end Positive
