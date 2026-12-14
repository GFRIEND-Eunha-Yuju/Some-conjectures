import Q474.Geometry.AmbientIdeal

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData ambientIdeal_data

variable {K : Type} [Field K] {Y : SchFT K} {s : Shape} {d : ℕ}

def polynomialIdeal (f : Y ⟶ target s (base (Sp K))) (p : MvPolynomial (Fin s.n) K)
    (hp : p.IsHomogeneous d) : Y.X.IdealSheafData :=
  (ambientIdeal s [p] (by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨d,hp⟩)).comap f.hom

theorem polynomialIdeal_stalk (f : Y ⟶ target s (base (Sp K))) (p : MvPolynomial (Fin s.n) K)
    (hp : p.IsHomogeneous d) (x : Y.X) :
    (polynomialIdeal f p hp).stalk x =
      Ideal.span {f.hom.rawMap (PSpace.poly (MvPolynomial.rename s.enum.symm p)) x} := by
  unfold polynomialIdeal ambientIdeal
  rw [PSpace.stalk_comap_zeroIdeal]
  apply congrArg Ideal.span
  ext a
  constructor
  · rintro ⟨⟨q,hq⟩,rfl⟩
    obtain rfl := List.mem_singleton.mp hq
    rfl
  · rw [Set.mem_singleton_iff]
    rintro rfl
    exact ⟨⟨p,by simp⟩,rfl⟩

set_option maxHeartbeats 1800000 in
theorem polynomialIdeal_data :
    Can (EFIELD k, ESCH k V, INPUT (t : Shape) (f : V ⟶ target t (base (Sp k)))
      (p : MvPolynomial (Fin t.n) k), ALL (d : ℕ) (hp : p.IsHomogeneous d),
        getE (polynomialIdeal f p hp)) := by
  eff_intro' k V t f p d hp
  unfold polynomialIdeal
  eff_apply SubAPI.idealPreimage (X := V) (Y := target t (base (Sp k))) <;> eff

end
end Q474.Geometry
