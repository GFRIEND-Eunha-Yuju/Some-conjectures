import ZeroJoinReflect
open AlgebraicGeometry CategoryTheory Bridge434.Cech
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} {U A B M : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Field M]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (x : Spec (CommRingCat.of M) ⟶ D.U)

theorem coord_inverse (f : A →+* M) :
    coord T.r (Spec.map (CommRingCat.ofHom f) ≫ T.r.inv) = f := by
  apply ring_ext
  rw [coord_spec]
  simp

def Chart.fiberEquiv :
    letI := (coord T.u x).toAlgebra
    {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x} ≃ (A →ₐ[U] M) := by
  letI := (coord T.u x).toAlgebra
  refine
    { toFun := fun a => { (coord T.r a.val) with commutes' := ?_ }
      invFun := fun f => ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ T.r.inv, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro u
    have he := congrArg (coord T.u) a.property
    rw [coord_comp T.r, T.target] at he
    exact DFunLike.congr_fun he u
  · apply coord_inj T.u
    rw [coord_comp T.r, T.target, coord_inverse]
    exact RingHom.ext fun u => f.commutes u
  · intro a
    apply Subtype.ext
    apply coord_inj T.r
    exact coord_inverse T (coord T.r a.val)
  · intro f
    apply AlgHom.ext
    intro a
    exact DFunLike.congr_fun (coord_inverse T f.toRingHom) a

theorem Chart.rows_equiv {m : ℕ} (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}) :
    T.rows r = (fun j i => T.fiberEquiv x (r j) (T.P.val i)) := rfl

#print axioms Chart.fiberEquiv
end
end ZeroJoin
