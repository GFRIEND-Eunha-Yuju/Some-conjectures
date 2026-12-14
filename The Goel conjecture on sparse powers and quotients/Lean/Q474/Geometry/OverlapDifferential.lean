import Q474.Geometry.AffineDifferential
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry
variable {K : Type} [Field K] (Y : SchFT K) [IsIntegral Y.X]
  (U V : Y.X.affineOpens) {n : ℕ}

def overlapDifferential (w : Fin n → Γ(Y.X,U.val)) (z : Fin n → Γ(Y.X,V.val))
    (d : Γ(Y.X,V.val)) (A : Fin n → Fin n → Γ(Y.X,V.val)) : Prop :=
  ∃ (W : Y.X.affineOpens) (i : W.val ≤ U.val) (j : W.val ≤ V.val) (h : Nonempty W.val),
    letI := h
    affineDifferential Y W (fun k => Y.X.presheaf.map (homOfLE i).op (w k))
      (fun k => Y.X.presheaf.map (homOfLE j).op (z k))
      (Y.X.presheaf.map (homOfLE j).op d)
      (fun k l => Y.X.presheaf.map (homOfLE j).op (A k l))

theorem affineGerm_res [Nonempty U.val] [Nonempty V.val] (i : V.val ≤ U.val)
    (a : Γ(Y.X,U.val)) :
    affineGerm Y V (Y.X.presheaf.map (homOfLE i).op a) = affineGerm Y U a := by
  unfold affineGerm
  erw [Y.X.germOs_res]
  rfl

theorem overlapDifferential_iff [Nonempty U.val] [Nonempty V.val]
    (w : Fin n → Γ(Y.X,U.val)) (z : Fin n → Γ(Y.X,V.val))
    (d : Γ(Y.X,V.val)) (A : Fin n → Fin n → Γ(Y.X,V.val)) :
    letI := Y.π.spFn.toAlgebra
    overlapDifferential Y U V w z d A ↔
      ∀ j, affineGerm Y V d • KaehlerDifferential.D K Y.X.Fn (affineGerm Y V (z j)) =
        ∑ i, affineGerm Y V (A i j) • dlog K (affineGerm Y U (w i)) := by
  let _ := Y.π.spFn.toAlgebra
  constructor
  · rintro ⟨W,i,j,h,H⟩
    letI := h
    simpa only [affineDifferential,affineGerm_res] using H
  · intro H
    have gen (T : Y.X.affineOpens) [Nonempty T.val] : genericPoint Y.X ∈ T.val :=
      (genericPoint_specializes (Classical.arbitrary T.val).val).mem_open T.val.isOpen
        (Classical.arbitrary T.val).property
    obtain ⟨W,hW,hx,h⟩ := exists_isAffineOpen_mem_and_subset
      (show genericPoint Y.X ∈ U.val ⊓ V.val from ⟨gen U,gen V⟩)
    refine ⟨⟨W,hW⟩,h.trans inf_le_left,h.trans inf_le_right,⟨⟨_,hx⟩⟩,?_⟩
    haveI : Nonempty (⟨W,hW⟩ : Y.X.affineOpens).val := ⟨⟨_,hx⟩⟩
    simpa only [affineDifferential,affineGerm_res Y U ⟨W,hW⟩ (h.trans inf_le_left),
      affineGerm_res Y V ⟨W,hW⟩ (h.trans inf_le_right)] using H

@[local effect] theorem semi_affine_nonempty :
    Can (EFIELD k, ESCH k X, INPUT W : X.X.affineOpens, semi (Nonempty W.val)) := by
  eff_intro' k X W
  eff_semi_via (W.val : Set X.X).Nonempty
  · rw [open_nonempty_iff_surjective X]
    eff
  · exact ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨x⟩ => ⟨x.val,x.property⟩⟩

attribute [local effect] semi_affineDifferential
set_option maxHeartbeats 2500000 in
theorem semi_overlapDifferential :
    Can (EFIELD k, ESCH k X, INPUT (U V : X.X.affineOpens) (m : ℕ)
      (w : Fin m → Γ(X.X,U.val)) (z : Fin m → Γ(X.X,V.val))
      (d : Γ(X.X,V.val)) (A : Fin m → Fin m → Γ(X.X,V.val)),
      ALL [IsIntegral X.X], semi (overlapDifferential X U V w z d A)) := by
  eff_intro' k X U V m w z d A
  unfold overlapDifferential
  eff

end
end Q474.Geometry
