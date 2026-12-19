import TestKltGeometry44
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000
namespace Positive.TheoremSix.KltDescent
open private cone_dvd from TestKltGeometry44
section Refinement
open OAI.NumberTheory.Vojta.Geometry Q478.Res.Glue
open KltTransport KltGerm
open private preserve from SixKltTransport
open private normalization_generic from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I A Y Z T B : Scheme.{0}}

/-- Every irreducible label over the original centre lies over a single point of the
finite fibre. Splitting before restriction is essential: the pullback of an irreducible
label along the detector need not itself be irreducible. -/
private theorem snc_one_branch [CompactSpace B] (f : B ⟶ Sp ℂ) (v : B ⟶ T)
    (r : T ⟶ X) [IsFinite r] (t : T) {n : ℕ} (D : Fin n → B.IdealSheafData)
    (snc : f.SNC D) (all : ∀ b : B, r (v b) = r t ↔ ∃ i, b ∈ (D i).support) :
    ∃ (J : Type) (_ : Finite J) (F : J → B.IdealSheafData), f.SNC F ∧
      (∀ j, IsIrreducible ((F j).support : Set B)) ∧
      ∀ b : B, v b = t ↔ ∃ j, b ∈ (F j).support := by
  obtain ⟨m,E,h,hs,irr,split⟩ := snc.split
  have above (j : Fin m) (b : B) (hb : b ∈ (E j).support) : r (v b) = r t :=
    (all b).mpr ⟨h j,(split.mem_iff _ b).mpr ⟨j,rfl,hb⟩⟩
  have unique (j : Fin m) : (v '' ((E j).support : Set B)).Subsingleton := by
    have sub : v '' ((E j).support : Set B) ⊆ r ⁻¹' {r t} := by
      rintro _ ⟨b,hb,rfl⟩
      exact above j b hb
    exact ((r.isDiscrete_preimage_singleton _).mono sub).subsingleton_of_isPreirreducible
      ((irr j).image _ v.continuous.continuousOn).2
  let J := {j : Fin m // t ∈ v '' ((E j).support : Set B)}
  refine ⟨J,inferInstance,E ∘ Subtype.val,hs.restrict Subtype.val_injective,
    fun j ↦ irr j.val,fun b ↦ ⟨?_,?_⟩⟩
  · intro he
    obtain ⟨i,hi⟩ := (all b).mp (congrArg r he)
    obtain ⟨j,_,hj⟩ := (split.mem_iff _ _).mp hi
    exact ⟨⟨j,b,hj,he⟩,hj⟩
  · rintro ⟨j,hj⟩
    exact unique j.val ⟨b,hj,rfl⟩ j.property

/-- Étale, possibly nonsurjective base change of a birational map of possibly
reducible schemes. Both dense open immersions persist because the vertical maps
are open, without an irreducibility hypothesis on either base. -/
private theorem birat_etale (q : Z ⟶ Y) (hq : Birat q) (e : A ⟶ Y) [Etale e] :
    Birat (pullback.snd q e) := by
  obtain ⟨U,i,hi,di,ho,do'⟩ := hq
  have s := IsPullback.of_hasPullback i (pullback.fst q e)
  have t := s.paste_vert (IsPullback.of_hasPullback q e)
  exact ⟨_,pullback.snd i (pullback.fst q e),inferInstance,
    isDominant_fst_of_isPullback_open s.flip (pullback.fst q e).isOpenMap,
    MorphismProperty.of_isPullback t inferInstance,
    isDominant_fst_of_isPullback_open t.flip e.isOpenMap⟩

/-- Lift by the Cartesian square, not by an equivariant resolution theorem. -/
private theorem lift_operator (q : Z ⟶ Y) (e : A ⟶ Y) (d : End A) (de : d ≫ e = e)
    (l : ℕ) (pow : d ^ l = 1) :
    ∃ D : End (pullback q e), D ≫ pullback.fst q e = pullback.fst q e ∧
      D ≫ pullback.snd q e = pullback.snd q e ≫ d ∧ D ^ l = 1 := by
  let j := pullback.fst q e
  let b := pullback.snd q e
  let D : End (pullback q e) := pullback.lift j (b ≫ d) (by
    rw [Category.assoc,de]; exact pullback.condition)
  have hj : D ≫ j = j := pullback.lift_fst ..
  have hb : D ≫ b = b ≫ d := pullback.lift_snd ..
  have iter (n : ℕ) : (D ^ n) ≫ j = j ∧ (D ^ n) ≫ b = b ≫ (d ^ n) := by
    induction n with
    | zero => simp [End.one_def]
    | succ n ih =>
      rw [pow_succ',pow_succ',End.mul_def,End.mul_def,Category.assoc,hj,Category.assoc,hb,
        ← Category.assoc (D ^ n) b,ih.2,Category.assoc]
      exact ⟨ih.1,rfl⟩
  refine ⟨D,hj,hb,?_⟩
  apply pullback.hom_ext
  · exact (iter l).1.trans (Category.id_comp _).symm
  · simpa only [pow,End.one_def,Category.comp_id,Category.id_comp,b] using (iter l).2

variable {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

omit [IsOpenImmersion i] in
private theorem resolve_point_fibre (hp : P.Resolves i π p) (x : π.An s₀)
    (hx : x.val.support ∉ range i) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ P.Y), IsProjective q ∧ Surjective q ∧ Birat q ∧
      ∃ (n : ℕ) (D : Fin n → Z.IdealSheafData), (q ≫ P.π).SNC D ∧
        ∀ z : Z, p (q z) = x.val.support ↔ ∃ k, z ∈ (D k).support := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have eq : x.val.hom ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom x.property).trans Sp.map_id
  have : LocallyOfFiniteType (x.val.hom ≫ π) := by rw [eq]; infer_instance
  have := locallyOfFiniteType_of_comp x.val.hom π
  have closed : IsClosed {x.val.support} := x.val.hom.closePoints_subset_preimage_closedPoints
    (show IsLocalRing.closedPoint ℂ ∈ closedPoints ↥(Sp ℂ) from isClosed_singleton)
  let U : P.Y.Opens := ⟨p ⁻¹' ({x.val.support} : Set X)ᶜ,closed.isOpen_compl.preimage p.continuous⟩
  have dense : DenseRange U.ι := by
    rw [DenseRange,U.range_ι]
    apply (show Dense (range P.j) from P.dense).mono
    rintro y hy he
    rw [← hp.preimage] at hy
    exact hx ((show p y = x.val.support from he) ▸ (show p y ∈ range i from hy))
  obtain ⟨M,q,hq,sur⟩ := resolve_open U.ι P.π inferInstance dense
  have : IsDominant M.j := ⟨M.dense⟩
  have : IsDominant U.ι := ⟨dense⟩
  have bir : Birat q := ⟨_,M.j,inferInstance,inferInstance,by rw [hq.comm]; infer_instance,
    by rw [hq.comm]; infer_instance⟩
  refine ⟨M.Y,q,hq.projective,sur,bir,M.n,M.V,by rw [hq.over]; exact M.snc,fun z ↦ ?_⟩
  have e : p (q z) ≠ x.val.support ↔ ∀ k, z ∉ (M.V k).support := by
    rw [← M.range,← hq.preimage,U.range_ι]; rfl
  simpa only [not_not,not_forall] using not_congr e

private theorem fibre_dvd (v : B ⟶ T) [IsProjective v] (t : T.pt ℂ) (b : B.pt ℂ)
    (hb : v.pt b = t) (D : End B) (l : ℕ) (hl : l.Prime) (pow : D ^ l = 1)
    (free : ∀ y : B.pt ℂ, D.pt y ≠ y) (pres : ∀ y : B.pt ℂ, v.pt y = t → v.pt (D.pt y) = t) :
    ∃ (J : Type) (_ : Finite J) (k : B ⟶ PSpace J) (w : {z : B.pt ℂ // v.pt z = t} → J → ℂ),
      IsClosedImmersion (prod.lift v k) ∧ (∀ s, PSpace.Rep (k.pt s.val) (w s)) ∧
      ∃ (H : Polynomial ℚ) (N : ℕ) (z : ℤ), H.eval 0 = l * (z : ℚ) ∧
        ∀ n ≥ N, H.eval (n : ℚ) = (finrank ℂ ↥(coneSeries w ^ n) : ℚ) ∧
          l ∣ finrank ℂ ↥(coneSeries w ^ n) := by
  subst t
  obtain ⟨J,fin,k,w,cl,rep,rot⟩ := equivariant_fibre_embedding v (v.pt b) D pres l hl.pos pow
  have := IsProjective.isProper v
  have : Fact l.Prime := ⟨hl⟩
  exact ⟨J,fin,k,w,cl,rep,cone_dvd v b D pres free l pow k w rep rot⟩

/-- Refine the resolution *below* the finite étale detector, then pull it back.
The lifted operator is free and of the same prime order. In the resulting smooth
projective modification of the same normalization the individual collided fibre
is supported on an SNC family of irreducible divisors. It is this fibre, not the
union over all branches above `x`, whose Hilbert polynomial is divisible at zero. -/
theorem collision_snc_hilbert (hp : P.Resolves i π p) (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] [ConnectedSpace A] (d : End A) (de : d ≫ e = e)
    (l : ℕ) (hl : l.Prime) (ord : orderOf d = l) (x : π.An s₀) (a : (e ≫ p).An x.val) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    let r := (e ≫ p).fromNormalization
    let t := u.pt a.val
    u.pt (d.pt a.val) = t →
      ∃ (B : Scheme.{0}) (m : B ⟶ A) (D : End B),
        IsProjective m ∧ Birat m ∧ D ≫ m = m ≫ d ∧ orderOf D = l ∧
        (∀ y : B.pt ℂ, D.pt y ≠ y) ∧
        let v := m ≫ u
        IsProjective v ∧ Birat v ∧ Smooth (v ≫ r ≫ π) ∧
        (∀ y : B.pt ℂ, v.pt y = t → v.pt (D.pt y) = t) ∧
        (∃ (L : Type) (_ : Finite L) (F : L → B.IdealSheafData), (v ≫ r ≫ π).SNC F ∧
          (∀ j, IsIrreducible ((F j).support : Set B)) ∧
          ∀ y : B, v y = t.support ↔ ∃ j, y ∈ (F j).support) ∧
        ∃ (J : Type) (_ : Finite J) (k : B ⟶ PSpace J) (w : {z : B.pt ℂ // v.pt z = t} → J → ℂ),
          IsClosedImmersion (prod.lift v k) ∧ (∀ s, PSpace.Rep (k.pt s.val) (w s)) ∧
          ∃ (H : Polynomial ℚ) (N : ℕ) (z : ℤ), H.eval 0 = l * (z : ℚ) ∧
            ∀ n ≥ N, H.eval (n : ℚ) = (finrank ℂ ↥(coneSeries w ^ n) : ℚ) ∧
              l ∣ finrank ℂ ↥(coneSeries w ^ n) := by
  have := hp.projective
  have := IsProjective.isProper p
  intro u r t hit
  obtain ⟨fr,hn,_,hu,bu⟩ := detector_modification hp e
  have free (z : A.pt ℂ) : d.pt z ≠ z := by
    intro eq
    have one := KltLocalFixed.deck_eq_one_of_fixed e d de z eq
    rw [one,orderOf_one] at ord
    exact hl.ne_one ord.symm
  have hx : x.val.support ∉ range i := by
    intro mem
    apply free a.val
    symm
    exact normalization_generic hp e (by rw [a.property]; exact mem) hit.symm
  obtain ⟨Z,q,proj,sur,bq,n,E,snc,all⟩ := resolve_point_fibre hp x hx
  let B := pullback q e
  let j := pullback.fst q e
  let m := pullback.snd q e
  let v := m ≫ u
  have cm : j ≫ q = m ≫ e := pullback.condition
  have bm : Birat m := birat_etale q bq e
  have pm : IsProjective m := inferInstance
  have pv : IsProjective v := IsProjective.comp m u
  have : Surjective m := inferInstance
  have := IsProjective.isProper m
  obtain ⟨b,hb⟩ := m.ac_surjective a.val
  have bt : v.pt b = t := by rw [Scheme.pt.pt_comp,hb]
  have pow : d ^ l = 1 := ord ▸ pow_orderOf_eq_one d
  obtain ⟨D,_,dm,powD⟩ := lift_operator q e d de l pow
  have nofix (z : B.pt ℂ) : D.pt z ≠ z := by
    intro eq
    apply free (m.pt z)
    rw [← Scheme.pt.pt_comp,← dm,Scheme.pt.pt_comp,eq]
  have ordD : orderOf D = l := by
    rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one powD) with one | he
    · apply (nofix b).elim
      rw [orderOf_eq_one_iff.mp one,End.one_def]; exact Scheme.pt.ext (Category.comp_id _)
    exact he
  have pres (z : B.pt ℂ) (hz : v.pt z = t) : v.pt (D.pt z) = t := by
    have md : m.pt (D.pt z) = d.pt (m.pt z) := by
      rw [← Scheme.pt.pt_comp,dm,Scheme.pt.pt_comp]
    rw [Scheme.pt.pt_comp,md]
    exact preserve (e ≫ p) d (by rw [← Category.assoc,de]) a.val t rfl hit (m.pt z) hz
  have comp : v ≫ r = (j ≫ q) ≫ p := by
    rw [cm,Category.assoc,Category.assoc,
      show u ≫ r = e ≫ p from Scheme.Hom.toNormalization_fromNormalization _]
  have factor : v ≫ r ≫ π = j ≫ q ≫ P.π := by
    rw [← Category.assoc,comp,Category.assoc,hp.over,Category.assoc]
  have snc' := snc.precomp j
  rw [← factor] at snc'
  refine ⟨B,m,D,pm,bm,dm,ordD,nofix,pv,bm.comp bu,snc'.smooth,pres,?_,
    fibre_dvd v t b bt D l hl powD nofix pres⟩
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have := IsProjective.isProper q
  have := QuasiCompact.compactSpace_of_compactSpace q
  have := QuasiCompact.compactSpace_of_compactSpace j
  refine snc_one_branch _ v r t.support _ snc' (fun y ↦ ?_)
  have rt : r t.support = x.val.support := by
    rw [← Scheme.pt.support_pt,show t = u.pt a.val from rfl,← Scheme.pt.pt_comp,
      show u ≫ r = e ≫ p from Scheme.Hom.toNormalization_fromNormalization _,a.property]
  rw [rt,← Scheme.Hom.comp_apply,comp,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,all]
  simp only [Scheme.IdealSheafData.support_comap]; rfl

end Refinement
#print axioms collision_snc_hilbert
end Positive.TheoremSix.KltDescent
