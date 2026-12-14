import Q474.Geometry.AffineDecEq
import Q474.Geometry.DifferentialTransfer
import Mathlib.AlgebraicGeometry.FunctionField

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry

variable {K : Type} [Field K] (Y : SchFT K) (W : Y.X.affineOpens)

def affineScalars : K →+* Γ(Y.X,W.val) :=
  (Y.X.presheaf.map (homOfLE (show W.val ≤ ⊤ from le_top)).op).hom.comp
    (Y.π.appTop.hom.comp (globalBase K).toRingHom)

theorem affineScalars_data :
    Can (EFIELD k, ESCH k X, INPUT V : X.X.affineOpens, getE (affineScalars X V)) := by
  eff_intro' k X V
  unfold affineScalars
  eff_change getE ((X.X.presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op).hom.comp
    (Sp.adj X.π))
  eff

variable [IsIntegral Y.X] [Nonempty W.val]

def affineGerm : Γ(Y.X,W.val) →+* Y.X.Fn :=
  Y.X.germOs W.val (genericPoint Y.X)
    ((genericPoint_specializes (Classical.arbitrary W.val).val).mem_open W.val.isOpen
      (Classical.arbitrary W.val).property)

theorem affineGerm_scalar (c : K) :
    affineGerm Y W (affineScalars Y W c) = Y.π.spFn c := by
  unfold affineGerm affineScalars
  rw [RingHom.comp_apply,RingHom.comp_apply]
  erw [Y.X.germOs_res]
  rw [Scheme.Hom.spFn_apply,Y.X.atGen_apply]
  erw [Scheme.Hom.spCoord_def,Scheme.Hom.rawMap_apply,Sp.raw_eq_germ,
    Scheme.Hom.mapOs_germOs]
  rfl

def affineFractionScalars : K →+* FractionRing Γ(Y.X,W.val) :=
  (algebraMap Γ(Y.X,W.val) (FractionRing Γ(Y.X,W.val))).comp (affineScalars Y W)

theorem affineFraction_equiv :
    letI := (affineFractionScalars Y W).toAlgebra
    letI := Y.π.spFn.toAlgebra
    ∃ e : FractionRing Γ(Y.X,W.val) ≃ₐ[K] Y.X.Fn, ∀ a : Γ(Y.X,W.val),
      e (algebraMap Γ(Y.X,W.val) (FractionRing Γ(Y.X,W.val)) a) = affineGerm Y W a := by
  let _ := (affineFractionScalars Y W).toAlgebra
  let _ := Y.π.spFn.toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen Y.X W.val W.property
  let e := IsLocalization.algEquiv (nonZeroDivisors Γ(Y.X,W.val))
    (FractionRing Γ(Y.X,W.val)) Y.X.functionField
  have he (a : Γ(Y.X,W.val)) :
      e (algebraMap Γ(Y.X,W.val) (FractionRing Γ(Y.X,W.val)) a) = affineGerm Y W a :=
    e.commutes a
  refine ⟨{ e.toRingEquiv with commutes' := ?_ },he⟩
  intro c
  exact (he (affineScalars Y W c)).trans (affineGerm_scalar Y W c)

variable {n : ℕ}

def affineDifferential (w z : Fin n → Γ(Y.X,W.val)) (d : Γ(Y.X,W.val))
    (A : Fin n → Fin n → Γ(Y.X,W.val)) : Prop :=
  letI := Y.π.spFn.toAlgebra
  ∀ j, affineGerm Y W d • KaehlerDifferential.D K Y.X.Fn (affineGerm Y W (z j)) =
    ∑ i, affineGerm Y W (A i j) • dlog K (affineGerm Y W (w i))

theorem affineDifferential_iff (w z : Fin n → Γ(Y.X,W.val)) (d : Γ(Y.X,W.val))
    (A : Fin n → Fin n → Γ(Y.X,W.val)) :
    letI := (affineFractionScalars Y W).toAlgebra
    let ι := algebraMap Γ(Y.X,W.val) (FractionRing Γ(Y.X,W.val))
    affineDifferential Y W w z d A ↔
      ∀ j, ι d • KaehlerDifferential.D K (FractionRing Γ(Y.X,W.val)) (ι (z j)) =
        ∑ i, ι (A i j) • dlog K (ι (w i)) := by
  let _ := (affineFractionScalars Y W).toAlgebra
  let _ := Y.π.spFn.toAlgebra
  let ι := algebraMap Γ(Y.X,W.val) (FractionRing Γ(Y.X,W.val))
  obtain ⟨e,he⟩ := affineFraction_equiv Y W
  apply forall_congr'
  intro j
  simpa only [ι,he] using (differential_row_equiv e (fun i => ι (w i))
    (ι (z j)) (ι d) (fun i => ι (A i j))).symm

set_option maxHeartbeats 2200000 in
theorem semi_affineDifferential :
    Can (EFIELD k, ESCH k X, INPUT (V : X.X.affineOpens) (m : ℕ)
      (f t : Fin m → Γ(X.X,V.val)) (b : Γ(X.X,V.val))
      (u : Fin m → Fin m → Γ(X.X,V.val)),
      ALL [IsIntegral X.X] [Nonempty V.val], semi (affineDifferential X V f t b u)) := by
  eff_intro' k X V m f t b u
  let _ := (affineFractionScalars X V).toAlgebra
  let ι := algebraMap Γ(X.X,V.val) (FractionRing Γ(X.X,V.val))
  eff_have : enumRing Γ(X.X,V.val)
  · eff
  eff_have : enumField (FractionRing Γ(X.X,V.val))
  · eff_apply affine_enumField k X V <;> eff
  eff_have : getE ι
  · unfold ι
    eff
  eff_have : getE (affineScalars X V)
  · eff_apply affineScalars_data k X V <;> eff
  eff_have : getE (algebraMap k (FractionRing Γ(X.X,V.val)))
  · eff_change getE (ι.comp (affineScalars X V))
    eff
  have he := affineDifferential_iff X V f t b u
  dsimp only at he
  rw [he]
  eff_apply differential_matrix_semi k (FractionRing Γ(X.X,V.val)) m
    (fun i => ι (f i)) (fun j => ι (t j)) (ι b) (fun i j => ι (u i j)) <;> eff

end
end Q474.Geometry
