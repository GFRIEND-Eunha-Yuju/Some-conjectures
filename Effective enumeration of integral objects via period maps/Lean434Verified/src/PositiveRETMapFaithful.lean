import PositiveRETMapSurj

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Positive

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem ret_faithful {T V B : SchFT ℂ} (q : V ⟶ B) [Etale q.hom]
    (f g : T ⟶ V) (h : f ≫ q = g ≫ q)
    (he : ∀ x : T.ratPt, f.pt x = g.pt x) : f = g := by
  have hh : f.hom ≫ q.hom = g.hom ≫ q.hom :=
    congrArg (fun a : T ⟶ B => a.hom) h
  let u := pullback.lift f.hom g.hom hh
  let d := pullback.diagonal q.hom
  let p := pullback.fst u d
  haveI : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion (pullback.diagonal q.hom))
  haveI : IsOpenImmersion d := inferInstanceAs (IsOpenImmersion (pullback.diagonal q.hom))
  haveI : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst u d))
  haveI : IsSFT p := by constructor <;> infer_instance
  let W : SchFT ℂ := ⟨pullback u d, p ≫ T.π⟩
  let j : W ⟶ T := ⟨p, rfl⟩
  haveI : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion (pullback.fst u d))
  haveI : IsIso p := by
    apply ret_surj j
    intro x
    have hx : x.val.hom ≫ f.hom = x.val.hom ≫ g.hom :=
      congrArg (fun y : V.ratPt => y.val.hom) (he x)
    have e : x.val.hom ≫ u = (x.val.hom ≫ f.hom) ≫ d := by
      apply pullback.hom_ext
      · simp [u, d]
      · simpa [u, d] using hx.symm
    let y : W.X.pt ℂ := ⟨pullback.lift _ _ e⟩
    have hy : p.pt y = x.val := Scheme.pt.ext (pullback.lift_fst ..)
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    change (p ≫ T.π).pt y = _
    rw [Scheme.pt.pt_comp, hy]
    exact x.property
  apply SFT.Hom.ext
  apply (cancel_epi p).mp
  have a := congrArg (fun k => k ≫ pullback.fst q.hom q.hom) (pullback.condition (f := u) (g := d))
  have b := congrArg (fun k => k ≫ pullback.snd q.hom q.hom) (pullback.condition (f := u) (g := d))
  simp [u, d] at a b
  exact a.trans b.symm

end Positive
