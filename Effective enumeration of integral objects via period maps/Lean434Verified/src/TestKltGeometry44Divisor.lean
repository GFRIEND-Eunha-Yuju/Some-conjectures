import TestKltGeometry44Sections
import OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary
import OAI.NumberTheory.Transcendence.Geo.Ideal.Power

/-!
# The exceptional Cartier divisor and the two towers of thickenings

We distinguish the scheme fibre of the modified Stein map from the reduced
SNC divisor. The two towers are cofinal, and the deck operator acts on both
scheme-theoretically. No reducedness of the scheme fibre is assumed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic Positive.PathGeneration
open Positive.PathGeneration.AtlasReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000
namespace Positive.TheoremSix.KltDescent
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I A T B : Scheme.{0}}

private theorem closed_point_map (ρ : T ⟶ Sp ℂ) [LocallyOfFiniteType ρ] (t : ρ.An s₀) :
    IsClosedImmersion t.val.hom := by
  have := LocallyOfFiniteType.jacobsonSpace ρ
  have e : t.val.hom ≫ ρ = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom t.property).trans Sp.map_id
  have : IsImmersion (t.val.hom ≫ ρ) := by rw [e]; infer_instance
  have := IsImmersion.of_comp t.val.hom ρ
  apply IsClosedImmersion.of_isPreimmersion
  rw [show range t.val.hom = {t.val.support} from
    Set.range_eq_singleton fun p ↦ congrArg t.val.hom (Subsingleton.elim p _)]
  exact t.val.hom.closePoints_subset_preimage_closedPoints
    (show IsLocalRing.closedPoint ℂ ∈ closedPoints ↥(Sp ℂ) from isClosed_singleton)

private theorem reduced_iso (i : A ⟶ B) [IsClosedImmersion i] (E : B.IdealSheafData)
    [AlgebraicGeometry.IsReduced E.subscheme] (same : range i = (E.support : Set B)) :
    ∃ h : red A ≅ E.subscheme, h.hom ≫ E.subschemeι = ι A ≫ i := by
  have eq : range (ι A ≫ i) = range E.subschemeι := by
    change range (i ∘ ι A) = _
    rw [range_comp,range_ι,image_univ,same,range_subschemeι]
  obtain ⟨f,hf⟩ := IsClosedImmersion.exists_lift_of_reduced (ι A ≫ i) E.subschemeι eq.le
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced E.subschemeι (ι A ≫ i) eq.ge
  exact ⟨⟨f,g,(cancel_mono (ι A ≫ i)).mp (by rw [Category.assoc,hg,hf,Category.id_comp]),
    (cancel_mono E.subschemeι).mp (by rw [Category.assoc,hf,hg,Category.id_comp])⟩,hf⟩

private theorem cofinal [CompactSpace B] (I E : B.IdealSheafData) (hc : E.IsCartier)
    [AlgebraicGeometry.IsReduced E.subscheme] (same : I.support = E.support) :
    I.radical = E ∧ ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, E ^ (c*n) ≤ I ^ n ∧ I ^ n ≤ E ^ n := by
  have h : I ≤ E := le_iff_support.mpr same.ge
  obtain ⟨c,hc⟩ := hc.fg.exists_pow_le same.le
  refine ⟨by rw [← vanishingIdeal_support,same,vanishingIdeal_support_of_reduced],c+1,
    Nat.succ_pos _,fun n ↦ ?_⟩
  rw [pow_mul,le_iff_stalk,le_iff_stalk (I := I ^ n)]
  simp only [stalk_pow]
  exact ⟨fun x ↦ Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ c)).trans
    (by simpa only [stalk_pow] using stalk_mono hc x)) _,
    fun x ↦ Ideal.pow_right_mono (stalk_mono h x) _⟩

private theorem periodic_ideal (D : End B) {l : ℕ} (pos : 0 < l) (pow : D ^ l = 1)
    (J : B.IdealSheafData) (h : J.comap D ≤ J) : J.comap D = J := by
  have aux (n : ℕ) : J.comap (D ^ n) ≤ J := by
    induction n with
    | zero => simp only [pow_zero,End.one_def,comap_id,le_refl]
    | succ n ih =>
      rw [pow_succ,End.mul_def,comap_comp]
      exact ((comap_mono D) ih).trans h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have le : J.comap (D ^ (n+1)) ≤ J.comap D := by
    rw [pow_succ,End.mul_def,comap_comp]
    exact (comap_mono D) (aux n)
  rw [pow,End.one_def,comap_id] at le
  exact le_antisymm h le

/-- The action on closed subschemes is compatible with all inclusions, including
those between the two different systems of infinitesimal neighbourhoods. -/
theorem invariant_subscheme_action (D : End B) {l : ℕ} (pow : D ^ l = 1)
    (free : ∀ z : B.pt ℂ, D.pt z ≠ z) :
    ∃ R : ∀ J : B.IdealSheafData, J.comap D = J → End J.subscheme,
      (∀ J h, R J h ≫ J.subschemeι = J.subschemeι ≫ D ∧ (R J h) ^ l = 1 ∧
        ∀ z : J.subscheme.pt ℂ, (R J h).pt z ≠ z) ∧
      ∀ J K hJ hK (le : J ≤ K), R K hK ≫ inclusion le = inclusion le ≫ R J hJ := by
  have lift (J : B.IdealSheafData) (h : J.comap D = J) :
      ∃ R : End J.subscheme, R ≫ J.subschemeι = J.subschemeι ≫ D := by
    have hker : J.subschemeι.ker ≤ (J.subschemeι ≫ D).ker := by
      rw [ker_subschemeι,← comap_eq_bot_iff,comap_comp,h,comap_eq_bot_iff,ker_subschemeι]
    exact ⟨_,IsClosedImmersion.lift_fac _ _ hker⟩
  choose R eq using lift
  refine ⟨R,fun J h ↦ ⟨eq J h,?_,?_⟩,?_⟩
  · have comm (n : ℕ) : (R J h ^ n) ≫ J.subschemeι = J.subschemeι ≫ (D ^ n) := by
      induction n with
      | zero => simp [End.one_def]
      | succ n ih =>
        rw [pow_succ',pow_succ',End.mul_def,End.mul_def,Category.assoc,eq,← Category.assoc,
          ih,Category.assoc]
    apply (cancel_mono J.subschemeι).mp
    rw [comm,pow,End.one_def,End.one_def,Category.comp_id,Category.id_comp]
  · intro z hz
    apply free (J.subschemeι.pt z)
    rw [← Scheme.pt.pt_comp,← eq J h,Scheme.pt.pt_comp,hz]
  · intro J K hJ hK le
    apply (cancel_mono J.subschemeι).mp
    rw [Category.assoc,inclusion_subschemeι,eq,Category.assoc,eq,← Category.assoc,
      inclusion_subschemeι]

private theorem fibre_invariant (v : B ⟶ T) (t : T.pt ℂ) [IsClosedImmersion t.hom]
    (D : End B) (σ : End T) (sq : D ≫ v = v ≫ σ) (fix : σ.pt t = t) {l : ℕ}
    (pos : 0 < l) (pow : D ^ l = 1) (E : B.IdealSheafData)
    [AlgebraicGeometry.IsReduced E.subscheme] (same : (pullback.fst v t.hom).ker.support = E.support) :
    let I := (pullback.fst v t.hom).ker
    ∀ n : ℕ, (I ^ n).comap D = I ^ n ∧ (E ^ n).comap D = E ^ n := by
  have pt : t.hom.ker.comap σ ≤ t.hom.ker := by
    rw [← comap_eq_bot_iff,← comap_comp,show t.hom ≫ σ = t.hom from congrArg Scheme.pt.hom fix,
      comap_eq_bot_iff]
  have hi : (pullback.fst v t.hom).ker.comap D = (pullback.fst v t.hom).ker := by
    apply periodic_ideal D pos pow
    rw [ker_fst_of_isClosedImmersion,← comap_comp,sq,comap_comp]
    exact (comap_mono v) pt
  have he : E.comap D = E := by
    apply periodic_ideal D pos pow
    apply le_iff_support.mpr
    rw [support_comap,← same,← support_comap,hi]
  intro I n
  dsimp only [I]
  rw [comap_pow,comap_pow,hi,he]
  exact ⟨rfl,rfl⟩

variable {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- From a single collision, obtain a reduced Cartier divisor on a smooth
modification. It is isomorphic over the modification to the reduction of the
single scheme fibre. Its powers are cofinal with the powers of the actual
fibre ideal. Both systems are stable under the lifted deck transformation,
so `invariant_subscheme_action` applies to all their terms and transitions. -/
theorem collision_snc_divisor (hp : P.Resolves i π p) (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] [ConnectedSpace A] (d : End A) (de : d ≫ e = e)
    (l : ℕ) (hl : l.Prime) (ord : orderOf d = l) (x : π.An s₀) (a : (e ≫ p).An x.val) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    let ρ := (e ≫ p).fromNormalization ≫ π
    let t := u.pt a.val
    u.pt (d.pt a.val) = t →
      ∃ (B : Scheme.{0}) (m : B ⟶ A) (D : End B),
        IsProjective m ∧ Birat m ∧ D ≫ m = m ≫ d ∧ orderOf D = l ∧
        (∀ y : B.pt ℂ, D.pt y ≠ y) ∧
        let v := m ≫ u
        let F := pullback v t.hom
        let j := pullback.fst v t.hom
        let f := ι F ≫ pullback.snd v t.hom
        IsProjective v ∧ Birat v ∧ Smooth (v ≫ ρ) ∧ IsClosedImmersion j ∧
        ConnectedSpace ↥(red F) ∧
        Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom ∧
        ∃ (L : Type) (inst : Fintype L) (V : L → B.IdealSheafData),
          letI := inst
          let E := ∏ k, V k
          (v ≫ ρ).SNC V ∧ (∀ k, IsIrreducible ((V k).support : Set B)) ∧
          E.IsCartier ∧ AlgebraicGeometry.IsReduced E.subscheme ∧ j.ker.radical = E ∧
          (∃ h : red F ≅ E.subscheme, h.hom ≫ E.subschemeι = ι F ≫ j) ∧
          (∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, E ^ (c*n) ≤ j.ker ^ n ∧ j.ker ^ n ≤ E ^ n) ∧
          ∀ n : ℕ, (j.ker ^ n).comap D = j.ker ^ n ∧ (E ^ n).comap D = E ^ n := by
  classical
  have := hp.projective
  have := IsProjective.isProper p
  intro u ρ t hit
  obtain ⟨B,m,D,pm,bm,dm,order,free,pv,bv,sm,_,⟨L,fin,V,snc,irr,all⟩,_⟩ :=
    collision_snc_hilbert hp e d de l hl ord x a hit
  let v := m ≫ u
  let j := pullback.fst v t.hom
  let := Fintype.ofFinite L
  let E := ∏ k, V k
  have := IsProjective.isProper m
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have := QuasiCompact.compactSpace_of_compactSpace e
  have := QuasiCompact.compactSpace_of_compactSpace m
  have := (detector_modification hp e).1
  have tt : ρ.pt t = s₀ := by
    change ((e ≫ p).fromNormalization ≫ π).pt ((e ≫ p).toNormalization.pt a.val) = _
    rw [← Scheme.pt.pt_comp,← Category.assoc,Scheme.Hom.toNormalization_fromNormalization,
      Scheme.pt.pt_comp,a.property,x.property]
  let T' : ρ.An s₀ := ⟨t,tt⟩
  have : IsClosedImmersion t.hom := closed_point_map ρ T'
  have cl : IsClosedImmersion j := inferInstance
  have hc : E.IsCartier := isCartier_prod (fun k _ ↦ snc.isCartier k)
  have : AlgebraicGeometry.IsReduced E.subscheme := MumfordTate.A.Boundary.prod_reduced snc
  have eq : range j = (E.support : Set B) := by
    rw [show j = pullback.fst v t.hom from rfl,Scheme.Pullback.range_fst,
      show range t.hom = {t.support} from
        Set.range_eq_singleton fun p ↦ congrArg t.hom (Subsingleton.elim p _)]
    ext y
    change v y = t.support ↔ y ∈ (∏ k, V k).support
    rw [mem_support_prod]
    simpa only [Finset.mem_univ,true_and] using all y
  have same : j.ker.support = E.support := by
    ext1
    rw [Scheme.Hom.support_ker,eq,E.support.isClosed.closure_eq]
  obtain ⟨rad,cof⟩ := cofinal j.ker E hc same
  obtain ⟨_,conn,glob⟩ := refined_fibre_sections hp e m bm sm T'
  refine ⟨B,m,D,pm,bm,dm,order,free,pv,bv,sm,cl,conn,glob,L,inferInstance,V,snc,irr,
    hc,inferInstance,rad,reduced_iso j E eq,cof,?_⟩
  obtain ⟨σ,comm,_,_⟩ := KltGerm.descend_power (e ≫ p) d (by rw [← Category.assoc,de]) l
    (ord ▸ pow_orderOf_eq_one d)
  have sq : D ≫ v = v ≫ σ := by
    unfold v u
    rw [← Category.assoc,dm,Category.assoc,Category.assoc,comm]
  have fix : σ.pt t = t := by
    change σ.pt ((e ≫ p).toNormalization.pt a.val) = t
    rw [← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp]
    exact hit
  exact fibre_invariant v t D σ sq fix hl.pos (order ▸ pow_orderOf_eq_one D) E same

#print axioms invariant_subscheme_action
#print axioms collision_snc_divisor
end Positive.TheoremSix.KltDescent
