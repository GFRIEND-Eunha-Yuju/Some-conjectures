import TestTwist58Chi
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

/-! Dévissage of additive invariants by stalks on a Noetherian scheme. -/
variable [AlgebraicGeometry.IsNoetherian X] {M N : ModSh.{0,0,0} X.𝒪}

lemma fpProd (hm : M.FP) (hn : N.FP) : (M.prod N).FP := by
  have h : (M.prod N).QC := by
    refine qc_iff_secModels.mpr fun U hu => secModels_iff.mpr fun x hx => ?_
    exact ((hm.qc.isBC_germ hu x hx).prod (hn.qc.isBC_germ hu x hx)).comp
      (IsBC.of_linearEquiv (ModSh.prodSec M N U))
  refine fp_iff_qc_ft.mpr ⟨h, h.ft_iff.mpr fun U hu => ?_⟩
  have := hm.finite_sec hu
  have := hn.finite_sec hu
  exact Module.Finite.equiv (ModSh.prodSec M N U).symm

lemma fpCopies (hm : M.FP) (k : ℕ) : (ModSh.pi (fun _ : Fin k => M)).FP := by
  have h : (ModSh.pi (fun _ : Fin k => M)).QC := by
    refine qc_iff_secModels.mpr fun U hu => secModels_iff.mpr fun x hx => ?_
    exact (IsBC.pi (fun _ : Fin k => hm.qc.isBC_germ hu x hx)).comp
      (IsBC.of_linearEquiv (ModSh.piSec (fun _ : Fin k => M) U))
  refine fp_iff_qc_ft.mpr ⟨h, h.ft_iff.mpr fun U hu => ?_⟩
  have := hm.finite_sec hu
  exact Module.Finite.equiv (ModSh.piSec (fun _ : Fin k => M) U).symm

omit [AlgebraicGeometry.IsNoetherian X] in
lemma openBC (i : Y ⟶ X) [IsOpenImmersion i] (M : ModSh.{0,0,0} X.𝒪) (y : Y) :
    Bijective (i.map𝒪.unitMod M y) :=
  ((i.map𝒪.unitMod M).isBC_iff_bijective i.bijective_mapOs).mp (i.map𝒪.isBC_unitMod M) y

/-- Extend the graph, not a chosen isomorphism: its two projections need only
be isomorphisms at one point. This avoids any global trivialization hypothesis. -/
lemma graph (hm : M.FP) (hn : N.FP) (x : X) (e : M x ≃ₗ[X.𝒪 x] N x) :
    ∃ (P : ModSh.{0,0,0} X.𝒪) (a : P.Hom M) (b : P.Hom N), P.FP ∧
      Bijective (a x) ∧ Bijective (b x) ∧
      ∀ y, Subsingleton (M y) → Subsingleton (N y) → Subsingleton (P y) := by
  obtain ⟨g,hg,ge⟩ := (hm x).exists_homRegAt e.toLinearMap
  obtain ⟨V,hV,hgV⟩ := hg.homRegOn
  obtain ⟨U,hUV,ho,hx⟩ := mem_nhds_iff.mp hV
  let V₀ : X.Opens := ⟨U,ho⟩
  let j := V₀.ι
  let t := j.map𝒪.unitMod N
  let v : Map j.map𝒪 M (j.map𝒪.pullMod N) := {
    stalk := fun y => (t y).comp (g (j y))
    good := Sheets.map_pull_iff.mpr fun y _ hs => t.regAt (hgV (hUV y.property) hs) }
  let y : V₀.toScheme := ⟨x,hx⟩
  let w := v.transpose.comp (M.fst N) - t.transpose.comp (M.snd N)
  have eq (m : M x) (n : N x) : w x (m,n) = 0 ↔ e m = n := by
    change v.transpose x m - t.transpose x n = 0 ↔ _
    rw [sub_eq_zero]
    have hb := (j.map𝒪.isPush_counitMod (j.map𝒪.pullMod N)).bijective_of_isInducing j.isOpenEmbedding.isInducing y
    change v.transpose (j y) m = t.transpose (j y) n ↔ _
    rw [← hb.injective.eq_iff, v.counitMod_transpose, t.counitMod_transpose]
    change t y (g x m) = t y n ↔ _
    rw [ge, (openBC j N y).injective.eq_iff]
    rfl
  have hq := ((j.map𝒪.isBC_unitMod N).qc hn.qc).pushMod j
  refine ⟨w.ker.mod, (M.fst N).comp w.ker.subtype, (M.snd N).comp w.ker.subtype,
    FP.ker w (fpProd hm hn) hq, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ (h : a = c)
    exact Subtype.ext (Prod.ext h (((eq a b).mp hab).symm.trans ((congrArg e h).trans ((eq c d).mp hcd))))
  · exact fun a => ⟨⟨(a,e a), (eq a _).mpr rfl⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ (h : b = d)
    exact Subtype.ext (Prod.ext (e.injective (((eq a b).mp hab).trans (h.trans ((eq c d).mp hcd).symm))) h)
  · exact fun b => ⟨⟨(e.symm b,b), (eq _ _).mpr (e.apply_symm_apply _)⟩,rfl⟩
  · intro z s r
    change Subsingleton ↥(w.ker z)
    have : Subsingleton ((M.prod N) z) := inferInstanceAs (Subsingleton (M z × N z))
    infer_instance

variable (F : ModSh.{0,0,0} X.𝒪 → ℤ)
omit [AlgebraicGeometry.IsNoetherian X] in
def IsAdd : Prop := ∀ {A B C : ModSh.{0,0,0} X.𝒪} {u : A.Hom B} {v : B.Hom C},
  ShortExact u v → A.FP → B.FP → C.FP → F B = F A + F C

variable (add : IsAdd F)
include add in
private lemma compare (f : M.Hom N) (hm : M.FP) (hn : N.FP)
    (h : ∀ T : ModSh.{0,0,0} X.𝒪, T.FP → (∀ y, Bijective (f y) → Subsingleton (T y)) → F T = 0) :
    F M = F N := by
  let r := f.codRestrict f.range (fun _ x => ⟨x,rfl⟩)
  have hr := FP.of_injective f.range.subtype f.range.subtype_injective (ModSh.QC.range f hm.qc hn.qc) hn
  have hk := FP.ker f hm hn.qc
  have hc := FP.coker f hm.qc hn
  have es : ShortExact f.ker.subtype r := by
    refine ⟨f.ker.subtype_injective, fun y a => ?_, ?_⟩
    · exact ⟨fun ha => ⟨⟨a,congrArg Subtype.val ha⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact Subtype.ext a.2⟩
    · rintro y ⟨a,b,hb⟩; exact ⟨b,Subtype.ext hb⟩
  have k := h _ hk (by
    intro y hy
    exact ⟨fun a b => Subtype.ext (hy.1 ((show f y a.val = 0 from a.2).trans (show f y b.val = 0 from b.2).symm))⟩)
  have c := h _ hc (by
    intro y hy
    change Subsingleton (N y ⧸ LinearMap.range (f y))
    rw [LinearMap.range_eq_top.mpr hy.2]; infer_instance)
  rw [add es hk hm hr, add f.range.shortExact hr hn hc, k, c, zero_add, add_zero]


include add in
lemma devissage (localize : ∀ (D : ModSh.{0,0,0} X.𝒪), D.FP → ∀ x : X,
    ∃ A B : ModSh.{0,0,0} X.𝒪, A.FP ∧ B.FP ∧ (∀ y, Subsingleton (D y) →
      Subsingleton (A y) ∧ Subsingleton (B y)) ∧ Nonempty (A x ≃ₗ[X.𝒪 x] B x) ∧
      (F A = F B → F D = 0)) (hm : M.FP) : F M = 0 := by
  suffices ∀ S : TopologicalSpace.Closeds X, ∀ D : ModSh.{0,0,0} X.𝒪, D.FP →
      (∀ y, y ∉ S → Subsingleton (D y)) → F D = 0 from this ⊤ M hm (fun _ h => (h trivial).elim)
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro D hd hs
    by_cases hx : (S : Set X).Nonempty
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨A,B,ha,hb,hsup,⟨e⟩,he⟩ := localize D hd x
      obtain ⟨P,a,b,hp,ba,bb,sp⟩ := graph ha hb x e
      have small (T : ModSh.{0,0,0} X.𝒪) (ht : T.FP) (tx : Subsingleton (T x))
          (ts : ∀ y, y ∉ S → Subsingleton (T y)) : F T = 0 := by
        obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp ((ht.ft x).eventually_subsingleton tx)
        let C : TopologicalSpace.Closeds X := ⟨(S : Set X) \ U,S.isClosed.sdiff ho⟩
        refine ih C (lt_of_le_not_ge (fun _ hy => hy.1) (fun h => (h hx).2 hu)) T ht ?_
        intro y hy
        by_cases h : y ∈ S
        · exact hU (by_contra fun hn => hy ⟨h,hn⟩)
        exact ts y h
      have both (y) (hy : y ∉ S) : Subsingleton (P y) ∧ Subsingleton (A y) ∧ Subsingleton (B y) := by
        obtain ⟨l,r⟩ := hsup y (hs y hy)
        exact ⟨sp y l r,l,r⟩
      apply he
      refine (compare F add a hp ha (fun T ht h => small T ht (h _ ba) ?_)).symm.trans
        (compare F add b hp hb (fun T ht h => small T ht (h _ bb) ?_))
      · intro y hy
        obtain ⟨l,r,_⟩ := both y hy
        exact h y ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩
      · intro y hy
        obtain ⟨l,_,r⟩ := both y hy
        exact h y ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩
    · have es : ShortExact (0 : D.Hom D) (0 : D.Hom D) := by
        have t (y : X) := hs y (fun hy => hx ⟨y,hy⟩)
        exact ⟨fun y _ _ _ => (t y).elim ..,fun y a => ⟨fun _ => ⟨0,(t y).elim ..⟩,fun _ => (t y).elim ..⟩,
          fun y _ => ⟨0,(t y).elim ..⟩⟩
      have := add es hd hd hd
      omega

#print axioms graph
#print axioms devissage
end Q478.Twist58
