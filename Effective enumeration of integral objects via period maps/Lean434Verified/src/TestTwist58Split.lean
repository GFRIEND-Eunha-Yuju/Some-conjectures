import TestTwist58Dev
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

/-! The complement of an open and closed section has rank one less,
by geometric fibres even over nonclosed points. -/
variable (p : W ⟶ Y) [IsFinite p] [Etale p] (i : Y ⟶ W) [IsOpenImmersion i]
    (s : i ≫ p = 𝟙 Y) (U : W.Opens) [IsClosedImmersion U.ι] (hc : (U : Set W) = (range i)ᶜ)

include s hc in
private lemma degreeAt {K : Type} [Field K] [IsAlgClosed K] (y : Y.pt K) :
    (U.ι ≫ p).finrank y.support + 1 = p.finrank y.support := by
  let T := {z : W.pt K // p.pt z = y}
  let t : T := ⟨i.pt y, by rw [← Scheme.pt.pt_comp,s,Scheme.pt.pt_id]⟩
  have : Finite T := p.finite_pointsFiber y
  let S : Set T := {t}
  have out (z : T) : z ∈ Sᶜ ↔ z.val.support ∈ U := by
    change z ≠ t ↔ z.val.support ∈ (U : Set W)
    rw [hc, mem_compl_iff, not_iff_not]
    constructor
    · rintro rfl; exact ⟨y.support,rfl⟩
    intro h
    have hr : range z.val.hom ⊆ range i := by
      rintro _ ⟨k,rfl⟩
      exact (z.val.specializes_support k).mem_open i.isOpenEmbedding.isOpen_range h
    let a : Y.pt K := ⟨IsOpenImmersion.lift i z.val.hom hr⟩
    have ha : i.pt a = z.val := Scheme.pt.ext (IsOpenImmersion.lift_fac _ _ _)
    have he := z.property
    rw [← ha, ← Scheme.pt.pt_comp, s, Scheme.pt.pt_id] at he
    exact Subtype.ext (ha.symm.trans (congrArg i.pt he))
  let g : {z : U.toScheme.pt K // (U.ι ≫ p).pt z = y} → ↥(Sᶜ) := fun z =>
    ⟨⟨U.ι.pt z.val,z.property⟩, (out _).mpr z.val.support.property⟩
  have bg : Bijective g := by
    constructor
    · intro a b e
      exact Subtype.ext (U.ι.pt_injective (congrArg (fun u : ↥(Sᶜ) => u.val.val) e))
    · rintro ⟨z,hz⟩
      have h := (out z).mp hz
      exact ⟨⟨z.val.restrict U h,by rw [Scheme.pt.pt_comp,Scheme.pt.pt_restrict]; exact z.property⟩,
        Subtype.ext (Subtype.ext (z.val.pt_restrict U h))⟩
  rw [(U.ι ≫ p).finrank_eq_card_pointsFiber y (fun a _ => (U.ι ≫ p).etaleAt a.support),
    p.finrank_eq_card_pointsFiber y (fun a _ => p.etaleAt a.support), Nat.card_congr (Equiv.ofBijective g bg)]
  have eq := Set.ncard_compl_add_ncard S
  rw [show S.ncard = 1 from Set.ncard_singleton _] at eq
  exact eq

include s hc in
lemma rank_complement (y : Y) : (U.ι ≫ p).finrank y + 1 = p.finrank y := by
  let K := Y.residueField y
  have h := degreeAt p i s U hc ((Y.ptRes y).map (algebraMap K (AlgebraicClosure K)))
  rwa [Scheme.pt.support_map,Scheme.pt.support_ptRes] at h

lemma chi_pull_comp (π : X ⟶ Sp ℂ) (f : Y ⟶ X) (g : W ⟶ Y) (M : ModSh.{0,0,0} X.𝒪) :
    chi (g ≫ f ≫ π) (g.map𝒪.pullMod (f.map𝒪.pullMod M)) =
      chi ((g ≫ f) ≫ π) ((g ≫ f).map𝒪.pullMod M) := by
  let u := g.map𝒪.unitMod (f.map𝒪.pullMod M)
  let v := f.map𝒪.unitMod M
  have b : (u.topComp v).IsBC := fun w =>
    (g.map𝒪.isBC_unitMod _ w).comp (f.map𝒪.isBC_unitMod M (g w))
  rw [Category.assoc,Scheme.Hom.map𝒪_comp]
  exact (chi_iso _ _ ((u.topComp v).isBC_iff_bijective_fromPull.mp b)).symm

lemma chi_pull_id (π : Y ⟶ Sp ℂ) (M : ModSh.{0,0,0} Y.𝒪) :
    chi ((𝟙 Y) ≫ π) ((𝟙 Y : Y ⟶ Y).map𝒪.pullMod M) = chi π M := by
  rw [Category.id_comp,Scheme.Hom.map𝒪_id]
  exact chi_iso _ (Map.topId M).fromPull ((Map.topId M).isBC_iff_bijective_fromPull.mp
    (fun _ => IsBC.id))

private lemma chi_prod (π : X ⟶ Sp ℂ) [IsProjective π] {M N : ModSh.{0,0,0} X.𝒪}
    (hm : M.FP) (hn : N.FP) : chi π (M.prod N) = chi π M + chi π N := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  refine chi_add π (f := M.inl N) (g := M.snd N) ⟨?_,?_,?_⟩ hm (fpProd hm hn) hn
  · exact fun _ _ _ h => congrArg Prod.fst h
  · rintro x ⟨a,b⟩
    exact ⟨fun e => ⟨a,Prod.ext rfl e.symm⟩, by rintro ⟨m,h⟩; exact (congrArg Prod.snd h).symm⟩
  · exact fun _ b => ⟨(0,b),rfl⟩

private lemma adj (j : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion j] (M : ModSh.{0,0,0} X.𝒪) :
    (∀ z, Bijective ((j.map𝒪.unitMod M).transpose (j z))) ∧
    (∀ x ∉ range j, Subsingleton ((j.map𝒪.pushMod (j.map𝒪.pullMod M)) x)) := by
  have h := (Map.isPush_iff_isClosedEmbedding j.isClosedEmbedding).mp
    (j.map𝒪.isPush_counitMod (j.map𝒪.pullMod M))
  refine ⟨fun z => ?_,h.2⟩
  have e : (j.map𝒪.counitMod (j.map𝒪.pullMod M) z) ∘ (j.map𝒪.unitMod M).transpose (j z) =
      j.map𝒪.unitMod M z := funext ((j.map𝒪.unitMod M).counitMod_transpose z)
  apply ((h.1 z).of_comp_iff' _).mp
  rw [e]; exact openBC j M z

include hc in
lemma chi_split [IsClosedImmersion i] (π : W ⟶ Sp ℂ) [IsProjective π]
    {M : ModSh.{0,0,0} W.𝒪} (hm : M.FP) :
    chi π M = chi (i ≫ π) (i.map𝒪.pullMod M) + chi (U.ι ≫ π) (U.ι.map𝒪.pullMod M) := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have h := (i.map𝒪.isBC_unitMod _).fp hm
  have h' := (U.ι.map𝒪.isBC_unitMod _).fp hm
  rw [← chi_push π i h.qc, ← chi_push π U.ι h'.qc, ← chi_prod π (h.pushMod i) (h'.pushMod U.ι)]
  refine chi_iso π ((i.map𝒪.unitMod M).transpose.prod (U.ι.map𝒪.unitMod M).transpose) fun w => ?_
  by_cases hw : w ∈ range i
  · obtain ⟨y,rfl⟩ := hw
    have b := (adj i M).1 y
    have t := (adj U.ι M).2 (i y) (by rw [U.range_ι,hc]; exact fun h => h ⟨y,rfl⟩)
    refine ⟨fun _ _ e => b.1 (congrArg Prod.fst e), ?_⟩
    rintro ⟨a,c⟩
    obtain ⟨z,hz⟩ := b.2 a
    exact ⟨z,Prod.ext hz (t.elim ..)⟩
  · have hu : w ∈ range U.ι := by rw [U.range_ι,hc]; exact hw
    obtain ⟨y,rfl⟩ := hu
    have b := (adj U.ι M).1 y
    have t := (adj i M).2 _ hw
    refine ⟨fun _ _ e => b.1 (congrArg Prod.snd e), ?_⟩
    rintro ⟨a,c⟩
    obtain ⟨z,hz⟩ := b.2 c
    exact ⟨z,Prod.ext (t.elim ..) hz⟩

#print axioms rank_complement
#print axioms chi_split
end Q478.Twist58
