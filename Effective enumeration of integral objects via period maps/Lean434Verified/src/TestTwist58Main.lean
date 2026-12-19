import TestTwist58Defect
import TestTwist58Split
import TestTwist58BC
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

/-! Finite étale multiplicativity by splitting off the diagonal after
self-base change. Neither the base nor the cover has to be integral. -/

private lemma chi_empty (π : X ⟶ Sp ℂ) [IsProjective π] (empty : ∀ _ : X, False)
    {M : ModSh.{0,0,0} X.𝒪} (hm : M.FP) : chi π M = 0 := by
  have e : ShortExact (0 : M.Hom M) (0 : M.Hom M) :=
    ⟨fun x => (empty x).elim,fun x => (empty x).elim,fun x => (empty x).elim⟩
  have := chi_add π e hm hm hm
  omega

/-- Multiplicativity for all finitely presented modules on a projective
complex scheme, including nonreduced schemes and degree zero. -/
theorem chi_etale (n : ℕ) (π : X ⟶ Sp ℂ) [IsProjective π]
    (f : Y ⟶ X) [IsFinite f] [Etale f] (deg : ∀ x, f.finrank x = n)
    {M : ModSh.{0,0,0} X.𝒪} (hm : M.FP) :
    chi (f ≫ π) (f.map𝒪.pullMod M) = (n : ℤ) * chi π M := by
  induction n generalizing X Y with
  | zero =>
    have := projective π f
    rw [Nat.cast_zero,zero_mul]
    refine chi_empty _ ?_ ((f.map𝒪.isBC_unitMod M).fp hm)
    intro y
    have h := f.one_le_finrank_map y
    rw [deg] at h
    omega
  | succ n ih =>
    have : AlgebraicGeometry.Surjective f := f.one_le_finrank_iff_surjective.mp (fun x => by
      change 1 ≤ f.finrank x
      rw [deg]; omega)
    apply sub_eq_zero.mp
    refine defect_of_push π f (n+1) ?_ hm
    intro N hn
    let p := pullback.fst f f
    let q := pullback.snd f f
    let i := pullback.diagonal f
    let U : (pullback f f : Scheme).Opens := ⟨(range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hc : (U : Set _) = (range i)ᶜ := rfl
    have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (by
      rw [U.range_ι,hc]; exact i.isOpenEmbedding.isOpen_range.isClosed_compl)
    have s : i ≫ p = 𝟙 Y := pullback.diagonal_fst f
    have d (y : Y) : (U.ι ≫ p).finrank y = n := by
      have e := rank_complement p i s U hc y
      rw [show p.finrank y = f.finrank (f y) from Scheme.Hom.finrank_pullback_fst f f y,deg] at e
      exact Nat.succ.inj e
    have := projective π f
    have := projective (f ≫ π) p
    obtain ⟨u,hu⟩ := selfBC f p q (IsPullback.of_hasPullback f f) hn.qc
    have c : q ≫ f ≫ π = p ≫ f ≫ π := by
      rw [← Category.assoc,← Category.assoc, show p ≫ f = q ≫ f from pullback.condition]
    have hp := (p.map𝒪.isBC_unitMod N).fp hn
    unfold defect
    rw [chi_iso _ u.fromPull (u.isBC_iff_bijective_fromPull.mp hu),
      chi_push (f ≫ π) q hp.qc, c, chi_split i U hc (p ≫ f ≫ π) hp,
      chi_pull_comp (f ≫ π) p i N, chi_pull_comp (f ≫ π) p U.ι N, s, chi_pull_id,
      ih (f ≫ π) (U.ι ≫ p) d hn, chi_push π f hn.qc, Nat.cast_succ]
    ring

variable (n : ℕ) (π : X ⟶ Sp ℂ) [IsProjective π] (f : Y ⟶ X) [IsFinite f] [Etale f]
    (deg : ∀ x, f.finrank x = n)
include deg

theorem chi_bc {M : ModSh.{0,0,0} X.𝒪} {N : ModSh.{0,0,0} Y.𝒪}
    (hm : M.FP) {u : Map f.map𝒪 M N} (hu : u.IsBC) :
    chi (f ≫ π) N = (n : ℤ) * chi π M := by
  rw [← chi_iso _ u.fromPull (u.isBC_iff_bijective_fromPull.mp hu)]
  exact chi_etale n π f deg hm

theorem chi_twist {M : ModSh.{0,0,0} X.𝒪} (hm : M.FP) (L : X.Line) :
    chi (f ≫ π) ((f.map𝒪.pullMod M).twist (f.lineMap L)) = (n : ℤ) * chi π (M.twist L) :=
  chi_bc n π f deg (hm.twist L) ((f.map𝒪.isBC_unitMod M).twist L)

theorem chi_line (L : X.Line) :
    chi (f ≫ π) (f.lineMap L).toMod = (n : ℤ) * chi π L.toMod :=
  chi_bc n π f deg L.fp (f.map𝒪.isBC_mapLine L)

theorem euler_etale : Positive.TheoremSix.Klt56.euler (f ≫ π) =
    (n : ℤ) * Positive.TheoremSix.Klt56.euler π :=
  chi_bc n π f deg (1 : X.Line).fp f.map𝒪.isBC_toMod

#print axioms chi_etale
#print axioms chi_twist
#print axioms chi_line
#print axioms euler_etale
end Q478.Twist58
