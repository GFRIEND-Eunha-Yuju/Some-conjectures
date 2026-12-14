import Q474.Geometry.AmbientIdeal

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData ambientIdeal_data

variable {K : Type} [Field K] {Y : SchFT K} {s : Shape}

def coordinateIdeal (f : Y ⟶ target s (base (Sp K))) (i : Fin s.n) :
    Y.X.IdealSheafData :=
  (ambientIdeal s [(MvPolynomial.X i : MvPolynomial (Fin s.n) K)] (by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨1,MvPolynomial.isHomogeneous_X _ _⟩)).comap f.hom

theorem coordinateIdeal_stalk (f : Y ⟶ target s (base (Sp K))) (i : Fin s.n)
    (x : Y.X) :
    (coordinateIdeal f i).stalk x =
      Ideal.span {f.hom.rawMap (PSpace.relX (Sp K) (s.enum.symm i)) x} := by
  unfold coordinateIdeal ambientIdeal
  rw [PSpace.stalk_comap_zeroIdeal]
  apply congrArg Ideal.span
  ext a
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    obtain rfl := List.mem_singleton.mp hp
    simp
  · rw [Set.mem_singleton_iff]
    rintro rfl
    exact ⟨⟨MvPolynomial.X i,by simp⟩,by simp⟩

set_option maxHeartbeats 1800000 in
theorem coordinateIdeal_data :
    Can (EFIELD k, ESCH k V, INPUT (t : Shape) (f : V ⟶ target t (base (Sp k)))
      (i : Fin t.n), getE (coordinateIdeal f i)) := by
  eff_intro' k V t f i
  unfold coordinateIdeal
  eff_apply SubAPI.idealPreimage (X := V) (Y := target t (base (Sp k))) <;> eff

end
end Q474.Geometry
