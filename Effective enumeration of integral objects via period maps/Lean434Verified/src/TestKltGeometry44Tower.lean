import TestKltGeometry44Formal

/-! # The formal cohomology of the actual Stein fibre

The ideal is the kernel of the scheme fibre inclusion, not the radical of
that kernel. The comparison below uses every positive power, not just a
nonreduced first neighbourhood. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Module Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic Positive.PathGeneration
open Positive.PathGeneration.AtlasReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1600000
namespace Positive.TheoremSix.KltDescent.Formal
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {E B T : Scheme.{0}}
open private closed_point_map from TestKltGeometry44Divisor
open private gaga from TestKltGeometry44Formal

lemma powers_le (I : B.IdealSheafData) {n m : ℕ} (h : n ≤ m) : I ^ (m+1) ≤ I ^ (n+1) := by
  rw [le_iff_stalk]
  intro x
  rw [stalk_pow,stalk_pow]
  exact Ideal.pow_le_pow_right (Nat.succ_le_succ h)

/-- Inverse limit of coherent cohomology, with actual restriction maps. -/
def compatible (I : B.IdealSheafData) (q : ℤ) :
    AddSubgroup (∀ n : ℕ, (I ^ (n+1)).subscheme.𝒪.self.H q) where
  carrier := {z | ∀ n m (h : n ≤ m), (inclusion (powers_le I h)).map𝒪.toMod.H q (z m) = z n}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := by
    intro x y hx hy n m h
    rw [Pi.add_apply,Pi.add_apply,map_add,hx n m h,hy n m h]
  neg_mem' := by
    intro x hx n m h
    rw [Pi.neg_apply,Pi.neg_apply,map_neg,hx n m h]

/-- The map from constant classes factors through the inverse limit. Every
projection followed by restriction and GAGA gives the same canonical map. -/
theorem through_powers {ρ : B ⟶ Sp ℂ} [IsQuasiProjective ρ]
    {f : E ⟶ Sp ℂ} [IsProjective f] {a : E ⟶ B} [IsClosedImmersion a]
    [AlgebraicGeometry.IsReduced E] (ha : a ≫ ρ = f) (I : B.IdealSheafData)
    (same : range a = (I.support : Set B)) (q : ℤ) :
    ∃ L : (betti f).H q →+ compatible I q, ∀ n : ℕ,
      ∃ u : E ⟶ (I ^ (n+1)).subscheme, u ≫ (I ^ (n+1)).subschemeι = a ∧
        ∀ c : (betti f).H q,
          (f.anUnit s₀).toMod.H q (u.map𝒪.toMod.H q ((L c).val n)) = (constants f).H q c := by
  obtain ⟨M,hM,hres⟩ := all_thickenings ha q
  let N (n : ℕ) := M (I ^ (n+1)) same
  let liftC (c : (betti f).H q) : compatible I q :=
    ⟨fun n ↦ N n c, fun n m h ↦ hres (I ^ (m+1)) (I ^ (n+1)) same same (powers_le I h) c⟩
  let L : (betti f).H q →+ compatible I q :=
    { toFun := liftC
      map_zero' := Subtype.ext (funext fun n ↦ map_zero (N n))
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ map_add (N n) x y) }
  exact ⟨L,fun n ↦ hM (I ^ (n+1)) same⟩

/-- Apply the comparison to the scheme fibre of a projective modification. -/
private lemma fibre_tower {ρ : T ⟶ Sp ℂ} [LocallyOfFiniteType ρ]
    (v : B ⟶ T) [IsProjective v] [IsQuasiProjective (v ≫ ρ)] (t : ρ.An s₀) (q : ℤ) :
    let F := pullback v t.val.hom
    let j := pullback.fst v t.val.hom
    let f := ι F ≫ pullback.snd v t.val.hom
    IsProjective f ∧ ∃ L : (betti f).H q →+ compatible j.ker q, ∀ n : ℕ,
      ∃ u : red F ⟶ (j.ker ^ (n+1)).subscheme,
        u ≫ (j.ker ^ (n+1)).subschemeι = ι F ≫ j ∧ ∀ c : (betti f).H q,
          (f.anUnit s₀).toMod.H q (u.map𝒪.toMod.H q ((L c).val n)) = (constants f).H q c := by
  intro F j f
  have := closed_point_map ρ t
  have := IsProjective.of_isClosedImmersion (ι F)
  have : IsProjective f := IsProjective.comp _ _
  have hj : IsClosedImmersion j := inferInstance
  have ht : t.val.hom ≫ ρ = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom t.property).trans Sp.map_id
  have ha : (ι F ≫ j) ≫ v ≫ ρ = f := by
    unfold j f
    rw [Category.assoc,← Category.assoc (pullback.fst _ _),pullback.condition,
      Category.assoc,ht,Category.comp_id]
  refine ⟨inferInstance,through_powers ha j.ker ?_ q⟩
  change range (j ∘ ι F) = _
  rw [range_comp,range_ι,image_univ,Scheme.Hom.support_ker,j.isClosedEmbedding.isClosed_range.closure_eq]

/-- A class of the reduction in the image of the constant sheaf is the
restriction of a compatible family. If it is nonzero, *each* term is nonzero. -/
theorem fibre_lift {ρ : T ⟶ Sp ℂ} [LocallyOfFiniteType ρ]
    (v : B ⟶ T) [IsProjective v] [IsQuasiProjective (v ≫ ρ)] (t : ρ.An s₀) (q : ℤ) :
    let F := pullback v t.val.hom
    let j := pullback.fst v t.val.hom
    let f := ι F ≫ pullback.snd v t.val.hom
    ∀ b : (red F).𝒪.self.H q, b ≠ 0 →
      (f.anUnit s₀).toMod.H q b ∈ range ((constants f).H q) →
      ∃ z : compatible j.ker q, ∀ n : ℕ, z.val n ≠ 0 ∧
        ∃ u : red F ⟶ (j.ker ^ (n+1)).subscheme,
          u ≫ (j.ker ^ (n+1)).subschemeι = ι F ≫ j ∧ u.map𝒪.toMod.H q (z.val n) = b := by
  intro F j f b hb h
  obtain ⟨c,hc⟩ := h
  obtain ⟨pf,L,hL⟩ := fibre_tower v t q
  refine ⟨L c,fun n ↦ ?_⟩
  obtain ⟨u,hu,hres⟩ := hL n
  have eq : u.map𝒪.toMod.H q ((L c).val n) = b := (gaga f q).1 ((hres c).trans hc)
  refine ⟨fun hz ↦ hb ?_,u,hu,eq⟩
  rw [← eq,hz,map_zero]

variable {X I A : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- On the very same SNC fibre forced by a collision, either the ordinary
constant-to-structure map misses a nonzero analytic class, or a nonzero
coherent class survives compatibly at every infinitesimal order. No Hodge
surjectivity or rational singularities theorem is assumed here. -/
theorem collision_tower (hp : P.Resolves i π p) (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] [ConnectedSpace A] (d : End A) (de : d ≫ e = e)
    (l : ℕ) (hl : l.Prime) (ord : orderOf d = l) (x : π.An s₀) (a : (e ≫ p).An x.val) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    let ρ := (e ≫ p).fromNormalization ≫ π
    let t := u.pt a.val
    u.pt (d.pt a.val) = t →
      ∃ (B : Scheme.{0}) (m : B ⟶ A), IsProjective m ∧ Birat m ∧
        let v := m ≫ u
        let F := pullback v t.hom
        let j := pullback.fst v t.hom
        let f := ι F ≫ pullback.snd v t.hom
        letI := (red F).𝒪.self.scalar f.spSections
        IsProjective v ∧ Birat v ∧ Smooth (v ≫ ρ) ∧ ConnectedSpace ↥(red F) ∧
        (∃ (L : Type) (_ : Finite L) (V : L → B.IdealSheafData), (v ≫ ρ).SNC V ∧
          (∀ k, IsIrreducible ((V k).support : Set B)) ∧
          ∀ y : B, v y = t.support ↔ ∃ k, y ∈ (V k).support) ∧
        ∃ q : ℕ, 0 < q ∧ ¬ l ∣ finrank ℂ ((red F).𝒪.self.H q) ∧
          ∃ b : (red F).𝒪.self.H q, b ≠ 0 ∧ (f.anUnit s₀).toMod.H q b ≠ 0 ∧
            ((f.anUnit s₀).toMod.H q b ∉ range ((constants f).H q) ∨
              ∃ z : compatible j.ker q, ∀ n : ℕ, z.val n ≠ 0 ∧
                ∃ k : red F ⟶ (j.ker ^ (n+1)).subscheme,
                  k ≫ (j.ker ^ (n+1)).subschemeι = ι F ≫ j ∧ k.map𝒪.toMod.H q (z.val n) = b) := by
  have := hp.projective
  have := IsProjective.isProper p
  intro u ρ t hit
  obtain ⟨B,m,pm,bm,pv,bv,sm,conn,snc,_,q,pos,nt,nd⟩ :=
    collision_snc_higher hp e d de l hl ord x a hit
  let v := m ≫ u
  let F := pullback v t.hom
  let f := ι F ≫ pullback.snd v t.hom
  have := (detector_modification hp e).1
  have tt : ρ.pt t = s₀ := by
    change ((e ≫ p).fromNormalization ≫ π).pt ((e ≫ p).toNormalization.pt a.val) = _
    rw [← Scheme.pt.pt_comp,← Category.assoc,Scheme.Hom.toNormalization_fromNormalization,
      Scheme.pt.pt_comp,a.property,x.property]
  have qp : IsQuasiProjective (v ≫ ρ) := by
    obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple P.π
    have := (hL.pull_affine e).isQuasiProjective (e ≫ P.π)
    have := IsProjective.isQuasiProjective m
    unfold v u ρ
    rw [Category.assoc,Scheme.Hom.toNormalization_fromNormalization_assoc,
      Category.assoc e,hp.over]
    exact IsQuasiProjective.comp _ _
  have := IsProjective.of_isClosedImmersion (ι F)
  have : IsProjective f := IsProjective.comp _ _
  obtain ⟨b,hb⟩ := exists_ne (0 : (red F).𝒪.self.H q)
  have hn : (f.anUnit s₀).toMod.H q b ≠ 0 := fun he ↦
    hb ((gaga f q).1 (he.trans (map_zero _).symm))
  refine ⟨B,m,pm,bm,pv,bv,sm,conn,snc,q,pos,nd,b,hb,hn,or_iff_not_imp_left.mpr ?_⟩
  intro h
  exact fibre_lift v (ρ := ρ) ⟨t,tt⟩ q b hb (not_not.mp h)

#print axioms through_powers
#print axioms fibre_lift
#print axioms collision_tower
end Positive.TheoremSix.KltDescent.Formal
