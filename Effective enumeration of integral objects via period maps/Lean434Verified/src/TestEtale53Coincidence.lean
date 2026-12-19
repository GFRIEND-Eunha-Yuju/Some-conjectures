import TestKlt51
import SixKltFixed

/-! # A point on the resolved graph of a stabilizer

The action on the smooth chart need not extend to its modification. Resolve
its rational graph instead. An invariant valuation produces a point where the
two projections agree, even if the entire fixed locus misses the good open.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
namespace Positive.TheoremSix.Etale53
open Comparison50 Comparison51
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open OAI.NumberTheory.Transcendence.Geo KltGerm KltPrime
open private stalk_square sp_inj basic_avoid basic_near on_stalk from SixKltPrime
variable {X A I : Scheme.{0}} {i : I ⟶ X} [IsOpenImmersion i]

/-- Use the prime-power slice rather than the prime-order slice in
`invariantTrait_of_regular`. We need the whole primary part of a stabilizer. -/
private theorem primary (π : X ⟶ Sp ℂ) (r : A ⟶ X) [Smooth (r ≫ π)]
    (D : End A) (t : (r ≫ π).An s₀) (base : D ≫ r = r) (fix : D.pt t.val = t.val)
    {p k : ℕ} (hp : p.Prime) (period : D ^ (p ^ k) = 1)
    (meets : ∃ y : A, y ⤳ t.val.support ∧ r y ∈ range i) : InvariantTrait i r D t.val := by
  have reg := ((r ≫ π).smoothAt t.val.support).isRegularLocalRing
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom t.property).trans Sp.map_id
  obtain ⟨f,hf,hfo⟩ := basic_near r i t.val meets
  let R := A.Os t.val.support
  let b : Sp R ⟶ A := (A.ptOs t.val.support).hom
  let e : R →+* ℂ := t.val.evalOs
  let s : ℂ →+* R := Sp.pre (b ≫ r ≫ π)
  have eq := congrArg Scheme.pt.support fix
  let σ : R →+* R := Scheme.Hom.mapOs' D t.val.support t.val.support eq
  have comm : Sp.map σ ≫ b = b ≫ D := stalk_square D eq
  have eb : Sp.map e ≫ b = t.val.hom := congrArg Scheme.pt.hom (Scheme.pt.ptOs_map_evalOs t.val)
  have sb : Sp.map s = b ≫ r ≫ π := Sp.map_pre _
  have es : e.comp s = RingHom.id ℂ := by
    apply sp_inj
    rw [Sp.map_comp,sb,← Category.assoc,eb,ht,Sp.map_id]
  have ss : σ.comp s = s := by
    apply sp_inj
    rw [Sp.map_comp,sb,← Category.assoc,comm,Category.assoc,← Category.assoc D,base]
  have ef : e.comp σ = e := by
    apply sp_inj
    apply (cancel_mono b).mp
    rw [Sp.map_comp,Category.assoc,comm,← Category.assoc,eb]
    exact congrArg Scheme.pt.hom fix
  obtain ⟨A,_,da,va,q,a,τ,_,_,nf,aq,tq,at',_⟩ := KltFixed.slice_prime_power s e σ
    (RingHom.congr_fun es) (RingHom.congr_fun ss) (RingHom.congr_fun ef)
    (on_stalk D b σ comm period) hp hf
  refine ⟨A,_,da,va,Sp.map q ≫ b,Sp.map a,Sp.map τ,?_,?_,?_,?_⟩
  · rw [← Category.assoc,← Sp.map_comp,aq,eb]
  · rw [← Sp.map_comp,at']
  · rw [← Category.assoc,← Sp.map_comp,tq,Sp.map_comp,Category.assoc,comm,Category.assoc]
  · let y : X.pt (FractionRing A) :=
      ⟨Sp.map (algebraMap A (FractionRing A)) ≫ (Sp.map q ≫ b) ≫ r⟩
    have good : y.support ∈ range i := hfo (basic_avoid q nf)
    obtain ⟨j,hj⟩ := (Scheme.pt.mem_range_pt_iff i y).mpr good
    exact ⟨j.hom,congrArg Scheme.pt.hom hj⟩

variable {π : X ⟶ Sp ℂ} {r : A ⟶ X} {v : pullback i r ⟶ Sp ℂ}
    {Z : Resolution.Model v} {g : Z.Y ⟶ A}

omit [IsOpenImmersion i] in
private theorem generic_ext (hg : Z.Resolves (pullback.snd i r) (r ≫ π) g)
    {T : Scheme.{0}} (a b : T ⟶ Z.Y) (e : a ≫ g = b ≫ g) (j : T ⟶ I)
    (hj : j ≫ i = a ≫ g ≫ r) : a = b := by
  let k := pullback.lift j (a ≫ g) (hj.trans (Category.assoc ..).symm)
  have hk : k ≫ pullback.snd i r = a ≫ g := pullback.lift_snd ..
  have h := hg.isPullback
  have eq (z : T ⟶ Z.Y) (hz : z ≫ g = a ≫ g) : z = k ≫ Z.j := by
    have he := h.lift_fst z k (hz.trans hk.symm)
    have hd := h.lift_snd z k (hz.trans hk.symm)
    rw [Category.comp_id] at hd
    rw [hd] at he
    exact he.symm
  exact (eq a rfl).trans (eq b e.symm).symm

/-- The second resolution is a graph, not an equivariant resolution. -/
theorem coincidence [Smooth (r ≫ π)] (hg : Z.Resolves (pullback.snd i r) (r ≫ π) g)
    (D : End A) (t : (r ≫ π).An s₀) (base : D ≫ r = r) (fix : D.pt t.val = t.val)
    {p k : ℕ} (hp : p.Prime) (period : D ^ (p ^ k) = 1)
    (meets : ∃ y : A, y ⤳ t.val.support ∧ r y ∈ range i)
    {w : pullback (pullback.snd i r) (g ≫ D) ⟶ Sp ℂ}
    {B : Resolution.Model w} {b : B.Y ⟶ Z.Y}
    (hb : B.Resolves (pullback.snd (pullback.snd i r) (g ≫ D)) Z.π b)
    (d : B.Y ⟶ Z.Y) (sq : d ≫ g = b ≫ g ≫ D) :
    ∃ z : B.π.An s₀, (b ≫ g).pt z.val = t.val ∧ b.pt z.val = d.pt z.val := by
  obtain ⟨R,_,_,_,c,a,σ,ac,aσ,σc,j,hj⟩ := primary π r D t base fix hp period meets
  let η := Sp.map (algebraMap R (FractionRing R))
  let m := pullback.lift j (η ≫ c) (hj.trans (Category.assoc ..).symm)
  have hm : (m ≫ Z.j) ≫ g = η ≫ c := by rw [Category.assoc,hg.comm]; exact pullback.lift_snd ..
  let n : Sp (FractionRing R) ⟶ pullback i r := pullback.lift j ((m ≫ Z.j) ≫ g ≫ D) (by
    rw [Category.assoc (m ≫ Z.j),Category.assoc g D,base,← Category.assoc,hm,Category.assoc]; exact hj)
  let o : Sp (FractionRing R) ⟶ pullback (pullback.snd i r) (g ≫ D) := pullback.lift n (m ≫ Z.j) (pullback.lift_snd ..)
  have ho : (o ≫ B.j) ≫ b ≫ g = η ≫ c := by
    rw [Category.assoc,← Category.assoc B.j,hb.comm,← Category.assoc,
      show o ≫ _ = m ≫ Z.j from pullback.lift_snd ..]; exact hm
  have := hb.projective
  have := hg.projective
  have := IsProjective.isProper b
  have := IsProjective.isProper g
  have hv {F : Scheme.{0}} (q : F ⟶ A) [IsProper q] : ValuativeCriterion q := by
    have h : IsProper q := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let Q : ValuativeCommSq (b ≫ g) :=
    { R := R, K := FractionRing R, i₁ := o ≫ B.j, i₂ := c, commSq := ⟨ho⟩ }
  obtain ⟨l,_,hl⟩ := ((hv (b ≫ g)).existence Q).exists_lift
  change l ≫ b ≫ g = c at hl
  have u : (σ ≫ l ≫ b) ≫ g = c ≫ D := by rw [Category.assoc,Category.assoc,hl,σc]
  have v' : (l ≫ d) ≫ g = c ≫ D := by rw [Category.assoc,sq,← Category.assoc b g D,← Category.assoc l (b ≫ g),hl]
  have eq : η ≫ σ ≫ l ≫ b = η ≫ l ≫ d := by
    apply generic_ext hg _ _ (by rw [Category.assoc η,Category.assoc η,u,v']) j
    rw [Category.assoc,← Category.assoc (σ ≫ l ≫ b),u,Category.assoc,base]; exact hj
  let Q' : ValuativeCommSq g :=
    { R := R, K := FractionRing R, i₁ := η ≫ l ≫ d, i₂ := c ≫ D,
      commSq := ⟨by rw [Category.assoc,v']; rfl⟩ }
  have cmp : σ ≫ l ≫ b = l ≫ d := congrArg CommSq.LiftStruct.l
    (((hv g).uniqueness Q').elim (⟨σ ≫ l ≫ b,eq,u⟩ : Q'.commSq.LiftStruct) ⟨l ≫ d,rfl,v'⟩)
  have ha : (a ≫ l) ≫ b ≫ g = t.val.hom := by rw [Category.assoc,hl,ac]
  refine ⟨⟨⟨a ≫ l⟩,?_⟩,Scheme.pt.ext ha,Scheme.pt.ext ?_⟩
  · apply Scheme.pt.ext
    change (a ≫ l) ≫ B.π = _
    rw [← hb.over,← hg.over,← Category.assoc b g,← Category.assoc,ha]
    exact congrArg Scheme.pt.hom t.property
  · change (a ≫ l) ≫ b = (a ≫ l) ≫ d
    rw [Category.assoc,Category.assoc,← cmp,← Category.assoc a σ,aσ]

#print axioms coincidence
end Positive.TheoremSix.Etale53
