import TestKlt56Pair
import TestEtale53Diagonal

/-! # Descent over an open subset of the base, without global comparison -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 2000000
namespace Positive.TheoremSix.Klt56
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open private closed_of_bijective from TestEtale53Reduced
open private transfer from TestEtale53Diagonal
variable {A B X Y : Scheme.{0}}

/-- A pointwise test on a single open suffices. Use the actual scheme
pullback on that open; it is not assumed reduced or flat over the resolution. -/
private theorem open_pair (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] (U : X.Opens)
    (p : Y ⟶ X) [IsProper p] [Surjective p] (e : A ⟶ Y) [IsFinite e] [Etale e]
    (r : B ⟶ X) [IsFinite r] (u : A ⟶ B) (sq : e ≫ p = u ≫ r)
    (uniq : ∀ (y : Y.pt ℂ) (t : B.pt ℂ), π.pt (p.pt y) = s₀ → (p.pt y).support ∈ U →
      r.pt t = p.pt y → ∃! a : A.pt ℂ, e.pt a = y ∧ u.pt a = t) :
    UniversallyOpen (r ∣_ U) ∧ UniversallyOpen (pullback.diagonal (r ∣_ U)) := by
  let V := p ⁻¹ᵁ U
  let W := r ⁻¹ᵁ U
  let E := e ⁻¹ᵁ V
  let P := p ∣_ U
  let R := r ∣_ U
  let q := e ∣_ V
  have sub : range (E.ι ≫ u) ⊆ range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨a,rfl⟩
    change (u ≫ r) (E.ι a) ∈ U
    rw [← sq]; exact a.property
  let v := IsOpenImmersion.lift W.ι (E.ι ≫ u) sub
  have eq : q ≫ V.ι = E.ι ≫ e := morphismRestrict_ι ..
  have ev : v ≫ W.ι = E.ι ≫ u := IsOpenImmersion.lift_fac ..
  have ep : P ≫ U.ι = V.ι ≫ p := morphismRestrict_ι ..
  have er : R ≫ U.ι = W.ι ≫ r := morphismRestrict_ι ..
  have c : q ≫ P = v ≫ R := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,ep,Category.assoc,er,← Category.assoc,eq,← Category.assoc v,ev,
      Category.assoc,sq,Category.assoc]
  let m := pullback.lift q v c
  let l := pullback.fst P R
  let k := pullback.snd P R
  have ml : m ≫ l = q := pullback.lift_fst ..
  have mk : m ≫ k = v := pullback.lift_snd ..
  have : IsFinite (m ≫ l) := by rw [ml]; infer_instance
  have : FormallyUnramified (m ≫ l) := by rw [ml]; infer_instance
  have := IsFinite.of_comp m l
  have := FormallyUnramified.of_comp m l
  let L := l ≫ V.ι
  let K := k ≫ W.ι
  have hL : m ≫ L = E.ι ≫ e := by unfold L; rw [← Category.assoc,ml,eq]
  have hK : m ≫ K = E.ι ≫ u := by unfold K; rw [← Category.assoc,mk,ev]
  have comm : K ≫ r = L ≫ p := by
    unfold K L
    rw [Category.assoc,← er,Category.assoc,← ep,← Category.assoc,← Category.assoc,
      show k ≫ R = l ≫ P from (pullback.condition ..).symm]
  let σ := L ≫ p ≫ π
  have test (z : σ.An s₀) : ∃! a : A.pt ℂ, e.pt a = L.pt z.val ∧ u.pt a = K.pt z.val := by
    apply uniq
    · exact z.property
    · rw [Scheme.pt.support_pt,show L = l ≫ V.ι from rfl,Scheme.pt.pt_comp,Scheme.pt.support_pt]
      exact (l.pt z.val).support.property
    · rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,comm]
  have char (a : E.toScheme.pt ℂ) (z : (pullback P R).pt ℂ) : m.pt a = z ↔
      e.pt (E.ι.pt a) = L.pt z ∧ u.pt (E.ι.pt a) = K.pt z := by
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,← hL,← hK,Scheme.pt.pt_comp,Scheme.pt.pt_comp]
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    rintro ⟨left,right⟩
    apply Scheme.pt.ext
    apply pullback.hom_ext
    · exact congrArg Scheme.pt.hom (V.ι.pt_injective left)
    · exact congrArg Scheme.pt.hom (W.ι.pt_injective right)
  have bij : Function.Bijective (m.an (π' := σ) (s := s₀) rfl) := by
    constructor
    · intro a b ab
      apply Subtype.ext
      apply E.ι.pt_injective
      exact (test (m.an (π' := σ) rfl b)).unique ((char a.val _).mp (congrArg Subtype.val ab))
        ((char b.val _).mp rfl)
    intro z
    obtain ⟨a,ha,_⟩ := test z
    obtain ⟨b,hb⟩ := (Scheme.pt.mem_range_pt_iff E.ι a).mpr (by
      rw [E.range_ι]
      change e a.support ∈ V
      rw [← Scheme.pt.support_pt,ha.1,show L = l ≫ V.ι from rfl,Scheme.pt.pt_comp,
        Scheme.pt.support_pt]
      exact (l.pt z.val).support.property)
    have hz := (char b z.val).mpr (by rw [hb]; exact ha)
    exact ⟨⟨b,by rw [Scheme.pt.pt_comp,hz]; exact z.property⟩,Subtype.ext hz⟩
  obtain ⟨cl,sur⟩ := closed_of_bijective m σ rfl bij
  have sp : Surjective P := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_morphismRestrict p U).flip (inferInstance : Surjective p)
  apply transfer P R m
  rw [ml]; infer_instance

variable {I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

theorem smooth_open (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    [IsProper p] (e : A ⟶ P.Y) [IsFinite e] [Etale e] :
    let r := (e ≫ p).fromNormalization ∣_ π.smoothLocus
    UniversallyOpen r ∧ UniversallyOpen (pullback.diagonal r) := by
  have : Surjective p := by
    have sub : range i ⊆ range p := by
      rintro _ ⟨x,rfl⟩
      exact ⟨P.j x,congrArg (fun l : I ⟶ X ↦ l x) hp.comm⟩
    exact ⟨fun x ↦ closure_minimal sub p.isClosedMap.isClosed_range (hd x)⟩
  let g := e ≫ p
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite g.fromNormalization := Positive.Whole.nf_fromNormalization g π
  exact open_pair π π.smoothLocus p e g.fromNormalization g.toNormalization
    g.toNormalization_fromNormalization.symm (smooth_pair hp hd hn e)

#print axioms smooth_open
end Positive.TheoremSix.Klt56
