import SaturatedAffine
import OrbitQuotients
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Finite étale quotient windows in §4.2 -/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {A : Atlas (Sp ℂ)} {J : ComplexAtlas A} {Z O T : SchFT ℂ}

namespace FiniteModelWindow

/-- On the étale locus the comparison with the scheme of pairs is finite
étale and surjective. The orbit test is only on complex points. -/
theorem pairs (hp : J.base = A.p) (c : J.obj ⟶ Z) [Etale c.hom]
    (ho : A.s ≫ c.hom = A.t ≫ c.hom)
    (horb : ∀ x y : J.obj.ratPt, c.pt x = c.pt y → ∃ r, J.source r = x ∧ J.target r = y) :
    IsFinite (pullback.lift A.s A.t ho) ∧ Etale (pullback.lift A.s A.t ho) ∧
      Surjective (pullback.lift A.s A.t ho) := by
  let l := pullback.lift A.s A.t ho
  have : Etale (l ≫ pullback.fst c.hom c.hom) := by rw [show l ≫ _ = A.s from pullback.lift_fst ..]; infer_instance
  have he := Etale.of_comp l (pullback.fst c.hom c.hom)
  have := proper_pairs J hp c ho
  exact ⟨Output.AtlasDiagonal.finite_of_proper_and_formallyUnramified l,he,
    surjective_pairs J hp c ho horb⟩

/-- Both end projections detect finiteness of a surjective étale comparison.
Descent of universal closedness is applied to the self pullback. -/
theorem finite_iff_endpoints (hp : J.base = A.p) (c : J.obj ⟶ Z)
    [Etale c.hom] [Surjective c.hom] (ho : A.s ≫ c.hom = A.t ≫ c.hom)
    (horb : ∀ x y : J.obj.ratPt, c.pt x = c.pt y → ∃ r, J.source r = x ∧ J.target r = y) :
    (IsFinite c.hom ↔ IsFinite A.s) ∧ (IsFinite c.hom ↔ IsFinite A.t) := by
  let l := pullback.lift A.s A.t ho
  obtain ⟨hl,_,hsur⟩ := pairs hp c ho horb
  have hf : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) c.hom :=
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
  have key (hc : UniversallyClosed c.hom) : IsFinite c.hom := by
    have : IsProper c.hom := by constructor
    exact Output.AtlasDiagonal.finite_of_proper_and_formallyUnramified c.hom
  constructor
  · constructor
    · intro hc
      rw [← pullback.lift_fst A.s A.t ho]
      infer_instance
    · intro hs
      have : IsFinite (l ≫ pullback.fst c.hom c.hom) := by unfold l; rwa [pullback.lift_fst]
      have := UniversallyClosed.of_comp_surjective l (pullback.fst c.hom c.hom)
      exact key (MorphismProperty.of_pullback_fst_of_descendsAlong (P := @UniversallyClosed) hf this)
  · constructor
    · intro hc
      rw [← pullback.lift_snd A.s A.t ho]
      infer_instance
    · intro ht
      have : IsFinite (l ≫ pullback.snd c.hom c.hom) := by unfold l; rwa [pullback.lift_snd]
      have := UniversallyClosed.of_comp_surjective l (pullback.snd c.hom c.hom)
      exact key (MorphismProperty.of_pullback_snd_of_descendsAlong (P := @UniversallyClosed) hf this)

variable {v : T ⟶ J.obj} {g : T ⟶ O}

/-- An orbit comparison on an open supplies actual arrows in the restricted
relation, together with the scheme-theoretic invariant equation. -/
theorem restricted_orbits [IsOpenImmersion v.hom] (Q : LocalOrbit J v g)
    (h : A.s ⁻¹' range v.hom = A.t ⁻¹' range v.hom) :
    let B := RestrictedAtlas.atlas J v h
    let K := RestrictedAtlas.complex J v h
    B.s ≫ g.hom = B.t ≫ g.hom ∧
      ∀ x y : T.ratPt, g.pt x = g.pt y → ∃ r, K.source r = x ∧ K.target r = y := by
  let B := RestrictedAtlas.atlas J v h
  let K := RestrictedAtlas.complex J v h
  let pb := RestrictedAtlas.target J v h
  refine ⟨Q.inv (RestrictedAtlas.map J v h) B.s B.t
    (RestrictedAtlas.source J v h).symm pb.w, ?_⟩
  intro x y hxy
  obtain ⟨r,hs,ht⟩ := Q.orbit x y hxy
  have hx : r.val.hom ≫ A.s = x.val.hom ≫ v.hom := congrArg (fun z : J.obj.ratPt ↦ z.val.hom) hs
  have hy : r.val.hom ≫ A.t = y.val.hom ≫ v.hom := congrArg (fun z : J.obj.ratPt ↦ z.val.hom) ht
  let a := pb.lift r.val.hom y.val.hom hy
  have ha : a ≫ RestrictedAtlas.map J v h = r.val.hom := pb.lift_fst ..
  have hat : a ≫ B.t = y.val.hom := pb.lift_snd ..
  have has' : a ≫ B.s = x.val.hom := by
    apply (cancel_mono v.hom).mp
    rw [Category.assoc, RestrictedAtlas.source, ← Category.assoc, ha, hx]
  refine ⟨⟨⟨a⟩,?_⟩,Subtype.ext (Scheme.pt.ext has'),Subtype.ext (Scheme.pt.ext hat)⟩
  apply Scheme.pt.ext
  change a ≫ B.s ≫ K.base = _
  rw [← Category.assoc,has']
  exact congrArg Scheme.pt.hom x.property

/-- Finiteness on an open can be tested on any open immersion presenting it. -/
theorem finite_iff_restrict {R X Y U : Scheme.{0}} {f : X ⟶ Y} {i : U ⟶ Y}
    [IsOpenImmersion i] {a : R ⟶ X} {p : R ⟶ U} (sq : IsPullback a p f i) :
    IsFinite p ↔ IsFinite (f ∣_ i.opensRange) := by
  refine ⟨?_,fun hf ↦ FiniteShrink.finite_of_square hf (by exact Set.Subset.rfl) sq⟩
  intro hp
  let V := i.opensRange
  let j := IsOpenImmersion.lift i V.ι (by rw [V.range_ι]; exact Set.Subset.rfl)
  have hj : j ≫ i = V.ι := IsOpenImmersion.lift_fac ..
  have pr := (isPullback_morphismRestrict f V).flip
  let b := sq.lift (f ⁻¹ᵁ V).ι ((f ∣_ V) ≫ j) (by rw [Category.assoc, hj, pr.w])
  have hba : b ≫ a = (f ⁻¹ᵁ V).ι := sq.lift_fst ..
  have hbp : b ≫ p = (f ∣_ V) ≫ j := sq.lift_snd ..
  have top : IsPullback b (f ∣_ V) p j := by
    refine IsPullback.of_right ?_ hbp sq
    rw [hba, hj]
    exact pr
  exact MorphismProperty.of_isPullback (P := @IsFinite) top hp

/-- The comparison is finite exactly when either endpoint is finite on the
image of the chart. No normality or groupoid laws are needed. -/
theorem local_iff (hp : J.base = A.p) [IsOpenImmersion v.hom] [Etale g.hom]
    [Surjective g.hom] (Q : LocalOrbit J v g) :
    (IsFinite g.hom ↔ IsFinite (A.s ∣_ v.hom.opensRange)) ∧
    (IsFinite g.hom ↔ IsFinite (A.t ∣_ v.hom.opensRange)) := by
  have h : A.s ⁻¹' range v.hom = A.t ⁻¹' range v.hom := Set.ext Q.sat
  obtain ⟨hi,ho⟩ := restricted_orbits Q h
  obtain ⟨hs,ht⟩ := finite_iff_endpoints (J := RestrictedAtlas.complex J v h)
    (restriction_base hp v h) g hi ho
  exact ⟨hs.trans (finite_iff_restrict (RestrictedAtlas.source_isPullback J v h)),
    ht.trans (finite_iff_restrict (RestrictedAtlas.target J v h))⟩

/-- A Cartesian restriction of a local quotient is still a local quotient
of the original atlas. -/
theorem restrict_local [IsOpenImmersion v.hom] (Q : LocalOrbit J v g)
    {Y B : SchFT ℂ} {j : B ⟶ O} {u : Y ⟶ T} {f : Y ⟶ B}
    [Mono j.hom] (pb : IsPullback u.hom f.hom g.hom j.hom) :
    LocalOrbit J (u ≫ v) f := by
  have h : A.s ⁻¹' range v.hom = A.t ⁻¹' range v.hom := Set.ext Q.sat
  obtain ⟨hi,ho⟩ := restricted_orbits Q h
  exact LocalOrbit.of_restriction v h (LocalOrbit.of_cartesian
    (J := RestrictedAtlas.complex J v h) (v := u) (g := f) (c := g) (j := j) pb hi ho)

/-- A finite étale quotient over a smooth affine open, in a prescribed
dense open of the atlas. Both schemes are affine and smooth. -/
theorem exists_window_of_quotients (hp : J.base = A.p) [IsAffine A.U]
    (hn : nnNormal A.U) (hc : SaturatedConnected J) (W : A.U.Opens)
    (hd : Dense (W : Set A.U))
    (q : ∀ V : A.U.Opens, Dense (V : Set A.U) → (∀ r, A.s r ∈ V ↔ A.t r ∈ V) →
      ∃ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
        Nonempty T.X ∧ IsOpenImmersion v.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
        Smooth O.π ∧ IsQuasiProjective O.π ∧ range v.hom ⊆ (V : Set A.U) ∧ LocalOrbit J v g) :
    ∃ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
      Nonempty T.X ∧ IsOpenImmersion v.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
      Smooth O.π ∧ IsQuasiProjective O.π ∧ range v.hom ⊆ (W : Set A.U) ∧ LocalOrbit J v g ∧
      IsFinite g.hom ∧ DenseRange v.hom ∧ IrreducibleSpace O.X ∧ IsAffine O.X ∧
      Smooth T.π ∧ IsAffine T.X := by
  have : Nonempty A.U := hc.1
  obtain ⟨V,_,_,hsat,hs,_,hle,hv,_⟩ := SaturatedAffine.exists_complex_le J W hd
  obtain ⟨Z,X,e,c,hx,he,hcSur,hcEt,hsm,_,hr,Q⟩ :=
    q V hv (fun r ↦ Set.ext_iff.mp (congrArg (fun U : A.R.Opens ↦ (U : Set A.R)) hsat) r)
  have hf : IsFinite c.hom := (local_iff hp Q).1.mpr
    (FiniteShrink.finite_restrict_of_le hs (show e.hom.opensRange ≤ V from hr))
  have : AlgebraicGeometry.IsIntegral Z.X :=
    (isIntegral_iff_irreducibleSpace_and_isReduced Z.X).mpr
      ⟨Q.irreducible hc hn, Smooth.isReduced Z.π⟩
  obtain ⟨O,j,hj,_,hi,ha,hsO,hq,_⟩ := coarse_affine_neighbourhood (Z := Z) ⊤ (by simp)
  obtain ⟨T,u,g,pb⟩ := coarse_pullback c j
  have hu : IsOpenImmersion u.hom := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) pb.flip hj
  have hv' : IsOpenImmersion (u ≫ e).hom := inferInstanceAs (IsOpenImmersion (u.hom ≫ e.hom))
  have hgf := MorphismProperty.of_isPullback (P := @IsFinite) pb hf
  have hgs := MorphismProperty.of_isPullback (P := @Surjective) pb hcSur
  have hge := MorphismProperty.of_isPullback (P := @Etale) pb hcEt
  have : Nonempty T.X := g.hom.surjective.nonempty
  have Q' := restrict_local (j := j) (u := u) (f := g) Q pb
  refine ⟨O,T,u ≫ e,g,‹Nonempty T.X›,hv',hgs,hge,hsO,hq,?_,Q',hgf,Q'.dense hc hn,hi,ha,?_,
    isAffine_of_isAffineHom g.hom⟩
  · rintro _ ⟨x,rfl⟩
    exact hle (hr (mem_range_self (u.hom x)))
  · rw [← g.over]
    infer_instance

/-- The input open need only be dense. No dimension assumption is needed. -/
theorem exists_window [GroupoidLaws A] (hp : J.base = A.p) [IsAffine A.U]
    (hn : nnNormal A.U) (hc : SaturatedConnected J) (W : A.U.Opens)
    (hd : Dense (W : Set A.U)) :
    ∃ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
      Nonempty T.X ∧ IsOpenImmersion v.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
      Smooth O.π ∧ IsQuasiProjective O.π ∧ range v.hom ⊆ (W : Set A.U) ∧ LocalOrbit J v g ∧
      IsFinite g.hom ∧ DenseRange v.hom ∧ IrreducibleSpace O.X ∧ IsAffine O.X ∧
      Smooth T.π ∧ IsAffine T.X := by
  have : Nonempty A.U := hc.1
  exact exists_window_of_quotients hp hn hc W hd
    (fun V hv _ ↦ (localSeparation_of_affine hp).window hp hn hc V hv)

end FiniteModelWindow

/-- The input and the first eight conclusions agree with `OpenQuotients`.
The same window also has a finite quotient map and two affine schemes. -/
def FiniteOpenQuotients : Prop :=
  ∀ (R : Atlas (Sp ℂ)) [GroupoidLaws R] (J : ComplexAtlas R), J.base = R.p →
    IsAffine R.U → nnNormal R.U → SaturatedConnected J → 0 < topologicalKrullDim R.U →
    ∀ V : R.U.Opens, Dense (V : Set R.U) → (∀ r, R.s r ∈ V ↔ R.t r ∈ V) →
    ∃ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
      Nonempty T.X ∧ IsOpenImmersion v.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
      Smooth O.π ∧ IsQuasiProjective O.π ∧ range v.hom ⊆ (V : Set R.U) ∧ LocalOrbit J v g ∧
      IsFinite g.hom ∧ IsAffine O.X ∧ IsAffine T.X

/-- Any construction of the original windows can be refined to finite affine ones. -/
theorem OpenQuotients.finite (q : OpenQuotients) : FiniteOpenQuotients := by
  intro R hR J hp ha hn hc hdim V hd _
  obtain ⟨O,T,v,g,ht,hv,hg,het,hsm,hpr,hsub,Q,hf,_,_,ho,_,ht'⟩ :=
    FiniteModelWindow.exists_window_of_quotients hp hn hc V hd (q R J hp ha hn hc hdim)
  exact ⟨O,T,v,g,ht,hv,hg,het,hsm,hpr,hsub,Q,hf,ho,ht'⟩

theorem FiniteOpenQuotients.toOpenQuotients (q : FiniteOpenQuotients) : OpenQuotients := by
  intro R hR J hp ha hn hc hdim V hd hsat
  obtain ⟨O,T,v,g,ht,hv,hg,het,hsm,hpr,hsub,Q,_⟩ := q R J hp ha hn hc hdim V hd hsat
  exact ⟨O,T,v,g,ht,hv,hg,het,hsm,hpr,hsub,Q⟩

theorem finiteOpenQuotients_iff : FiniteOpenQuotients ↔ OpenQuotients :=
  ⟨FiniteOpenQuotients.toOpenQuotients, OpenQuotients.finite⟩

theorem finiteOpenQuotients : FiniteOpenQuotients := openQuotients.finite

#print axioms FiniteModelWindow.pairs
#print axioms FiniteModelWindow.local_iff
#print axioms FiniteModelWindow.exists_window
#print axioms finiteOpenQuotients_iff
#print axioms finiteOpenQuotients
end Positive.Active
end
