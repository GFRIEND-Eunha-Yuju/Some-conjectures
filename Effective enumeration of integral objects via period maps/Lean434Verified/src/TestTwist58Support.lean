import TestTwist58Main
import TestDiscrepancy56Sheets
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.QC
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3000000
namespace Q478.Twist58
variable {X Y Z W : Scheme.{0}}

/-! Degree, restriction and descent of Euler multiplication from a projective
closed support, with no projectivity requirement on the ambient varieties. -/
open Q478.Discrepancy56

lemma quotient_bc {R S A B : Type} [CommRing R] [CommRing S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B]
    (σ : R →+* S) (hs : Function.Surjective σ) {g : A → B} (hg : IsBC σ g)
    (kill : ∀ r, σ r = 0 → ∀ a : A, r • a = 0) : Bijective g := by
  let t : R →+* Module.End R A := Module.toModuleEnd R A
  have h : RingHom.ker σ ≤ RingHom.ker t := fun r hr => LinearMap.ext (kill r hr)
  let ρ := σ.liftOfSurjective hs ⟨t,h⟩
  let : Module S A := Module.compHom A ρ
  let v : A →ₛₗ[σ] A := ⟨AddMonoidHom.id A, fun r a => by
    change t r a = ρ (σ r) a
    rw [show ρ (σ r) = t r from σ.liftOfSurjective_comp_apply hs ⟨t,h⟩ r]⟩
  obtain ⟨u,hu⟩ := hg.exists_lift v
  exact ⟨(show Function.LeftInverse u g from hu).injective, hg.surjective hs⟩

lemma push_of_annihilation (j : Z ⟶ X) [IsClosedImmersion j] (M : ModSh.{0,0,0} X.𝒪)
    (hs : ∀ x ∉ range j, Subsingleton (M x))
    (hk : ∀ z r, j.map𝒪 z r = 0 → ∀ m : M (j z), r • m = 0) :
    (j.map𝒪.unitMod M).IsPush := by
  apply (Map.isPush_iff_isClosedEmbedding j.isClosedEmbedding).mpr
  exact ⟨fun z => quotient_bc (A := M (j z)) (B := j.map𝒪.pullMod M z) (R := X.𝒪 (j z))
    (S := Z.𝒪 z) (j.map𝒪 z) (j.stalkMap_surjective z) (j.map𝒪.isBC_unitMod M z) (hk z),hs⟩

lemma chi_of_push (π : X ⟶ Sp ℂ) (j : Z ⟶ X) [IsFinite j]
    {M : ModSh.{0,0,0} X.𝒪} {P : ModSh.{0,0,0} Z.𝒪} {c : Map j.map𝒪 M P}
    (hc : c.IsPush) (hp : P.QC) : chi π M = chi (j ≫ π) P := by
  let := M.scalar π.spSections
  let := P.scalar (j ≫ π).spSections
  have he : j.map𝒪.LiesOver (RingHom.id ℂ) π.spSections (j ≫ π).spSections :=
    (j.comp_spSections π).symm
  unfold chi
  congr 1
  funext i
  rw [(LinearEquiv.ofBijective (c.HLinear he i) (hc.bijective_H_affine hp i)).finrank_eq]

variable [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f] [Etale f] (j : Z ⟶ X)

/-- Degree is unchanged by *arbitrary* base change, including disconnected
or nonreduced support. No function field of the support is used. -/
theorem sheet_baseChange (z : Z) :
    (pullback.fst j f).finrank z = sheetDegree f :=
  (Scheme.Hom.finrank_pullback_fst f j z).trans (sheetDegree_eq_finrank f (j z)).symm

theorem line_restrict (π : Z ⟶ Sp ℂ) [IsProjective π] (L : Z.Line) :
    chi (pullback.fst j f ≫ π) ((pullback.fst j f).lineMap L).toMod =
      (sheetDegree f : ℤ) * chi π L.toMod :=
  chi_line _ π _ (sheet_baseChange f j) L

theorem twist_restrict (π : Z ⟶ Sp ℂ) [IsProjective π] {P : ModSh.{0,0,0} Z.𝒪}
    (hp : P.FP) (L : Z.Line) :
    chi (pullback.fst j f ≫ π) (((pullback.fst j f).map𝒪.pullMod P).twist
      ((pullback.fst j f).lineMap L)) = (sheetDegree f : ℤ) * chi π (P.twist L) :=
  chi_twist _ π _ (sheet_baseChange f j) hp L

/-- The source of the support is projective, not the source of `f`.
This also covers sheaves identified by a noncanonical base change map. -/
theorem chi_supported [IsFinite j] (π : X ⟶ Sp ℂ) [IsProjective (j ≫ π)]
    {M : ModSh.{0,0,0} X.𝒪} {N : ModSh.{0,0,0} Y.𝒪} {P : ModSh.{0,0,0} Z.𝒪}
    (hm : M.QC) (hp : P.FP) {c : Map j.map𝒪 M P} (hc : c.IsPush)
    {v : Map f.map𝒪 M N} (hv : v.IsBC) :
    chi (f ≫ π) N = (sheetDegree f : ℤ) * chi π M := by
  let p := pullback.fst j f
  let q := pullback.snd j f
  obtain ⟨u,hu⟩ := finiteBC f j p q (IsPullback.of_hasPullback _ _) hc hm hp.qc
  have e : q ≫ f ≫ π = p ≫ j ≫ π := by
    rw [← Category.assoc,← Category.assoc,show p ≫ j = q ≫ f from pullback.condition]
  rw [← chi_iso _ v.fromPull (v.isBC_iff_bijective_fromPull.mp hv),
    chi_iso _ u.fromPull (u.isBC_iff_bijective_fromPull.mp hu),
    chi_push _ q ((p.map𝒪.isBC_unitMod P).qc hp.qc),e,chi_of_push π j hc hp.qc]
  exact chi_etale _ _ _ (sheet_baseChange f j) hp

#print axioms push_of_annihilation
#print axioms sheet_baseChange
#print axioms line_restrict
#print axioms twist_restrict
#print axioms chi_supported
end Q478.Twist58
