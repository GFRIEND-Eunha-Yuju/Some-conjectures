import PositiveProjectedPatch
import PositiveProjectedUnion

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
namespace Positive
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem projected_scheme {F I : Type} [Field F] [Finite I] {X : Scheme.{0}}
    (π : X ⟶ Sp F) [LocallyOfFiniteType π] [QuasiCompact π]
    (v : I → X.Raw) (hv : ∀ i, X.RegOn ⊤ (v i)) :
    ∃ P : Projected F I, ∀ x, P.Holds (RingHom.id _) x ↔
      ∃ y : X.pt F, π.pt y = Sp.pt (RingHom.id F) ∧ ∀ i, y.eval (v i) = x i := by
  classical
  obtain ⟨L, cover⟩ := Patch.exists_cover π
  have localImage (c : Patch π) := projected_patch c.chart v
    (fun i t _ => hv i t trivial)
  choose Q hQ using localImage
  refine ⟨Projected.unions (L.map Q), fun x => ?_⟩
  rw [Projected.holds_unions]
  constructor
  · rintro ⟨P,hP,hx⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hP
    obtain ⟨y,hy,_,he⟩ := (hQ c x).mp hx
    exact ⟨y,hy,he⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨c,hc,hu⟩ := cover y.support
    exact ⟨Q c,List.mem_map.mpr ⟨c,hc,rfl⟩,(hQ c x).mpr ⟨y,hy,hu,he⟩⟩

end Positive
