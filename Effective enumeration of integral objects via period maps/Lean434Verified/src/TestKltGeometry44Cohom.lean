import TestKltGeometry44Restriction

/-! # A cohomological obstruction on the individual collided exceptional fibre -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.QC OAI.NumberTheory.Transcendence.ModSh
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic Positive.PathGeneration
open Positive.PathGeneration.AtlasReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000
namespace Positive.TheoremSix.KltDescent
namespace Euler
variable {Y : Scheme.{0}} {J : Type} [Finite J]
local notation "α" => planeSections ℂ J
open private dim from TestKltGeometry44Euler

/-- Compare the sheaf-theoretic section functor with actual global functions. -/
private lemma constants_rank (f : Y ⟶ Sp ℂ)
    (hf : Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom) :
    letI := Y.𝒪.self.scalar f.spSections
    finrank ℂ (Y.𝒪.self.H 0) = 1 := by
  let := Y.𝒪.self.scalar f.spSections
  let := Module.compHom Y.𝒪.self.Sections f.spSections
  let F := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom
  have germ (a : ℂ) (y : Y) : f.spSections a y () = Y.germOs ⊤ y trivial (F a) := by
    change f.spCoord a y = _
    rw [Scheme.Hom.spCoord_def,Scheme.Hom.rawMap_apply,Sp.raw_eq_germ]
    exact f.mapOs_germOs ⊤ y trivial (Sp.global a)
  let g : ℂ →ₗ[ℂ] Y.𝒪.self.Sections :=
    { toFun := f.spSections
      map_add' := map_add f.spSections
      map_smul' := fun a b => map_mul f.spSections a b }
  have bg : Function.Bijective g := by
    constructor
    · intro a b e
      apply hf.1
      apply Y.germOs_ext
      intro y _
      change Y.germOs ⊤ y trivial (F a) = Y.germOs ⊤ y trivial (F b)
      rw [← germ,← germ]
      exact congrArg (fun s : Y.𝒪.self.Sections => s y ()) e
    · intro s
      let t := Y.𝒪.toSec ⊤ s
      obtain ⟨a,ha⟩ := hf.2 (Y.fromSec ⊤ t)
      refine ⟨a,?_⟩
      ext y u
      change f.spSections a y () = s y ()
      rw [germ,show F a = Y.fromSec ⊤ t from ha,Y.germOs_fromSec]
      rfl
  rw [← (Y.𝒪.self.hZeroLinear f.spSections).finrank_eq,
    ← (LinearEquiv.ofBijective g bg).finrank_eq,Module.finrank_self]

omit [Finite J] in
private lemma dim_closed (j : Y ⟶ Plane.space ℂ J) [IsClosedImmersion j]
    (f : Y ⟶ Sp ℂ) (ho : j ≫ prod.fst = f) (i : ℤ) :
    letI := Y.𝒪.self.scalar f.spSections
    dim (j.map𝒪.pushMod Y.𝒪.self) i = (finrank ℂ (Y.𝒪.self.H i) : ℚ) := by
  let := Y.𝒪.self.scalar f.spSections
  let := (j.map𝒪.pushMod Y.𝒪.self).scalar α
  have he : j.map𝒪.LiesOver (RingHom.id ℂ) α f.spSections := by
    rw [← ho]; exact (j.comp_spSections prod.fst).symm
  let g := (j.map𝒪.counitMod Y.𝒪.self).HLinear he i
  have bg := (j.map𝒪.isPush_counitMod Y.𝒪.self).bijective_H_closed
    (IsClosedImmersion.isClosedEmbedding j) i
  exact congrArg (Nat.cast : ℕ → ℚ) (LinearEquiv.ofBijective g bg).finrank_eq

omit [Finite J] in
private lemma obstruct (j : Y ⟶ Plane.space ℂ J) [IsClosedImmersion j]
    (f : Y ⟶ Sp ℂ) (ho : j ≫ prod.fst = f)
    (hf : Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    (l : ℕ) (hl : l.Prime) (he : ∃ z : ℤ, chi (j.map𝒪.pushMod Y.𝒪.self) = l * (z : ℚ)) :
    letI := Y.𝒪.self.scalar f.spSections
    ∃ q : ℕ, 0 < q ∧ Nontrivial (Y.𝒪.self.H q) ∧ ¬ l ∣ finrank ℂ (Y.𝒪.self.H q) := by
  let := Y.𝒪.self.scalar f.spSections
  obtain ⟨z,hz⟩ := he
  let h (i : ℕ) := finrank ℂ (Y.𝒪.self.H i)
  let g (i : ℕ) := (-1 : ℤ)^i * (h i : ℤ)
  let U := Finset.range (Nat.card J + 1)
  have sum : ∑ i ∈ U, g i = (l : ℤ) * z := by
    apply (show Function.Injective (Int.cast : ℤ → ℚ) from Int.cast_injective)
    rw [Int.cast_mul,Int.cast_natCast,← hz,chi,Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dim_closed j f ho]
    simp only [g,h,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  have h0 : g 0 = 1 := by simp [g,h,constants_rank f hf]
  by_contra! bad
  have hdvd : (l : ℤ) ∣ ∑ i ∈ U.erase 0, g i := by
    apply Finset.dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_right
    apply Int.natCast_dvd_natCast.mpr
    by_cases non : Nontrivial (Y.𝒪.self.H i)
    · exact bad i (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1) non
    · have : Subsingleton (Y.𝒪.self.H i) := not_nontrivial_iff_subsingleton.mp non
      simp [h,Module.finrank_zero_of_subsingleton]
  have one : (l : ℤ) ∣ (1 : ℕ) := by
    rw [Nat.cast_one,← h0,eq_sub_of_add_eq' (Finset.sum_erase_add _ g
      (show 0 ∈ U from Finset.mem_range.mpr (Nat.succ_pos _))),sum]
    exact dvd_sub (dvd_mul_right ..) hdvd
  exact hl.not_dvd_one (Int.natCast_dvd_natCast.mp one)

end Euler

local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I A : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- A prime collision forces positive coherent cohomology on the reduction of
one Stein fibre of a smooth projective modification, with dimension not even
zero modulo the order of the collision. The reduction has SNC support. -/
theorem collision_snc_higher (hp : P.Resolves i π p) (e : A ⟶ P.Y)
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
        let f := ι F ≫ pullback.snd v t.hom
        letI := (red F).𝒪.self.scalar f.spSections
        IsProjective v ∧ Birat v ∧ Smooth (v ≫ ρ) ∧ ConnectedSpace ↥(red F) ∧
        (∃ (L : Type) (_ : Finite L) (V : L → B.IdealSheafData), (v ≫ ρ).SNC V ∧
          (∀ j, IsIrreducible ((V j).support : Set B)) ∧
          ∀ y : B, v y = t.support ↔ ∃ j, y ∈ (V j).support) ∧
        finrank ℂ ((red F).𝒪.self.H 0) = 1 ∧
        ∃ q : ℕ, 0 < q ∧ Nontrivial ((red F).𝒪.self.H q) ∧
          ¬ l ∣ finrank ℂ ((red F).𝒪.self.H q) := by
  have := hp.projective
  have := IsProjective.isProper p
  intro u ρ t hit
  obtain ⟨B,m,_,pm,bm,_,_,_,pv,bv,sm,_,snc,J,fin,k,w,cl,rep,_,N,_,_,tail⟩ :=
    collision_snc_hilbert hp e d de l hl ord x a hit
  have tt : ρ.pt t = s₀ := by
    change ((e ≫ p).fromNormalization ≫ π).pt ((e ≫ p).toNormalization.pt a.val) = _
    rw [← Scheme.pt.pt_comp,← Category.assoc,Scheme.Hom.toNormalization_fromNormalization,
      Scheme.pt.pt_comp,a.property,x.property]
  let v := m ≫ u
  have := IsProjective.isProper v
  let F := pullback v t.hom
  let f := ι F ≫ pullback.snd v t.hom
  let j := ι F ≫ prod.lift (pullback.snd v t.hom) (pullback.fst v t.hom ≫ k)
  obtain ⟨_,conn,hf⟩ := refined_fibre_sections hp e m bm sm ⟨t,tt⟩
  obtain ⟨cj,he⟩ := Euler.fibre_chi v t k w rep l
    (eventually_atTop.2 ⟨N,fun n hn ↦ (tail n hn).2⟩)
  exact ⟨B,m,pm,bm,pv,bv,sm,conn,snc,Euler.constants_rank f hf,
    Euler.obstruct j f (by simp [j,f]) hf l hl he⟩

#print axioms collision_snc_higher
end Positive.TheoremSix.KltDescent
