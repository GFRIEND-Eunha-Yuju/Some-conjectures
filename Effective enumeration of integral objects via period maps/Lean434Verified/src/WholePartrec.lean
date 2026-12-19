import PlaceRaw
import PositiveSingleNode
import PositiveTensorFinite
import OAI.NumberTheory.EffectiveVojta.ProjectivePatches

/-! # §3.1: projective modifications and the finite-input search

The projective coordinates belong to the modification, not to its finite
étale cover. Only the latter morphism supplies finite multiplication tables.
The morphism to the general type target is used on an open only.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Target
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

/-- The graph on one dense target patch works simultaneously over all larger
number fields. No finiteness hypothesis on the map to the node. -/
theorem graph_targets {F : IntermediateField ℚ ℂ} [NumberField F]
    {X Y Z : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (π : X ⟶ Sp qbar) [LocallyOfFiniteType π]
    (f : X ⟶ Z) [Etale f] (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    {u : Eqns k} (hn : NodeImage T ι u) (hc : (f ≫ ι) ≫ scalarProjection U = π)
    (ρ : Y ⟶ Sp F) [IsProper ρ] [Smooth ρ] [IsIntegral Y] [GeometricallyIrreducible ρ]
    (e : ProjectiveEmbedding ρ) (g : X ⟶ Y) [IsDominant g]
    (hd : 0 < topologicalKrullDim Y) (hsec : HasSection ρ)
    (hbase : g ≫ ρ = π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom)
    (a : X ⟶ D.U) (ha : a = (f ≫ ι) ≫ chartProjection T)
    (h : pullback D.t a ⟶ X) (ha' : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hπ' : h ≫ π = pullback.snd D.t a ≫ π) (hg' : h ≫ g = pullback.snd D.t a ≫ g) :
    ∃ (W : X.Opens) (v : Fin e.n → X.Raw) (P : Projected qbar (Fin k ⊕ Fin e.n)),
      (∀ i, X.RegOn W (v i)) ∧ DominantTargets T F u P ∧
      ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔ ∃ z : X.pt qbar,
        π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
        (∀ i, z.eval (baseCoords T.l (f ≫ ι) i) = x i) ∧ ∀ i, z.eval (v i) = y i := by
  obtain ⟨i,hi⟩ := dense_patch g e
  let W := g ⁻¹ᵁ (e.patch i).U
  let v := densePatchCoords g e i
  have hv : ∀ j, X.RegOn W (v j) := densePatchCoords_reg g e i
  have hw := (TopologicalSpace.noetherianSpace_iff_opens X).mp inferInstance W
  obtain ⟨P,hP⟩ := projected_raw π W hw (baseCoords T.l (f ≫ ι)) v
    (baseCoords_reg _ _ W) hv
  refine ⟨W,v,P,hv,targets_of_raw T P hP ?_,hP⟩
  intro M hM hFM
  let σ := (IntermediateField.inclusion hFM).toRingHom
  let b := pullback.fst ρ (Sp.map σ)
  let ρ' := pullback.snd ρ (Sp.map σ)
  have sq : IsPullback b ρ' ρ (Sp.map σ) := IsPullback.of_hasPullback _ _
  obtain ⟨hp',hs',hgM,hy',hd',hsec'⟩ := target_base sq hd hsec
  have : IsFinite b := MorphismProperty.of_isPullback sq.flip (finite_base hFM)
  obtain ⟨g',hgb,hgρ⟩ := lift_base hbase hFM sq
  refine ⟨_,ρ',hp',hs',hy',hgM,embeddingBase sq e,rfl,hd',hsec',?_⟩
  refine arrow_dominates T π f ι u hn hc (embeddingBase sq e) rfl i g' hgρ W ?_ ?_
    v ?_ a ha h ha' hπ' ?_
  · rw [embeddingBase_patch, ← Scheme.Hom.comp_preimage, hgb]
  · apply dense_of_finite_image b
    rw [← Set.image_comp]
    change Dense ((g' ≫ b) '' (W : Set X))
    rw [hgb]
    exact hi
  · intro z _ l
    unfold v
    rw [embeddingBase_ev, densePatchCoords_eval, ← Scheme.pt.pt_comp, hgb]
    rfl
  · apply sq.hom_ext
    · simp only [Category.assoc, hgb, hg']
    · rw [Category.assoc, Category.assoc, hgρ, ← Category.assoc h π, hπ', Category.assoc]
end Target

section Tables
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- Separating vectors and a simultaneous eigenvector of multiplication by
all their entries. Only the ring of the modification chart occurs as base. -/
def Table (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (n l : ℕ) : Prop :=
  ∃ (v : Bool → Fin n → B) (L : Fin l → B) (C : Bool → Fin n → Fin l → Fin l → A),
    ∀ φ : B →+* qbar,
      (fun a => φ (L a)) ≠ 0 ∧
      (∀ s j a, φ (v s j) * φ (L a) = ∑ b, φ (algebraMap A B (C s j a b)) * φ (L b)) ∧
      (∑ i, φ (v true i) * φ (v false i) = 1) ∧
      ∀ ψ : B →+* qbar, φ.comp (algebraMap A B) = ψ.comp (algebraMap A B) →
        φ ≠ ψ → ∑ i, φ (v true i) * ψ (v false i) = 0

theorem Table.pad {n l n' l' : ℕ} (t : Table A B n l) (hn : n ≤ n') (hl : l ≤ l') :
    Table A B n' l' := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨v,L,C,h⟩ := t
  refine ⟨fun s => Fin.append (v s) 0, Fin.append L 0,
    fun s => Fin.append (fun j => Fin.append (fun a => Fin.append (C s j a) 0) 0) 0, ?_⟩
  intro φ
  obtain ⟨hne,he,hd,ho⟩ := h φ
  refine ⟨fun hzero => hne (funext fun i => ?_),?_,?_,?_⟩
  · simpa using congrFun hzero (Fin.castAdd e i)
  · intro s j a
    rw [Fin.sum_univ_add]
    cases j using Fin.addCases <;> cases a using Fin.addCases <;>
      simp [Fin.append_left, Fin.append_right, he]
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hd]
  · intro ψ ha hne'
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, ho ψ ha hne']

/-- Uniform bounds are obtained *after* taking the local finite étale algebras. -/
theorem tables [Module.Finite A B] [Algebra.FormallyUnramified A B] :
    ∃ n l, ∀ n' l', n ≤ n' → l ≤ l' → Table A B n' l' := by
  obtain ⟨n,l,v,L,C,h⟩ := normalization_witness A A B
  have t : Table A B n l := ⟨v,L,C,h qbar⟩
  exact ⟨n,l,fun _ _ => t.pad⟩
end Tables

section Projective
open MvPolynomial
variable {U : Type} [CommRing U] {k m : ℕ}

/-- Rewrite coefficients from the tensor base, leaving the projective ratios
as independent variables. -/
theorem relative_poly (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (p : MvPolynomial (Fin m) (qbar ⊗[ℤ] U)) :
    ∃ f : MvPolynomial (Fin k ⊕ Fin m) qbar, ∀ (x : U →+* qbar) (y : Fin m → qbar),
      f.eval₂ (RingHom.id qbar) (Sum.elim (fun j => x (l j)) y) = p.eval₂ (tensorEval x) y := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f,hf⟩ := tensor_poly l hl a
    refine ⟨rename Sum.inl f, fun x y => ?_⟩
    rw [eval₂_rename,eval₂_C]
    exact hf x
  | add _ _ ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    exact ⟨f+g,fun x y => by rw [eval₂_add,eval₂_add,hf,hg]⟩
  | mul_X _ i ha =>
    obtain ⟨f,hf⟩ := ha
    exact ⟨f * X (Sum.inr i),fun x y => by rw [eval₂_mul,eval₂_mul,hf,eval₂_X,eval₂_X]; rfl⟩

variable {N : Scheme.{0}} {R : Type} [CommRing R]
  (f : N ⟶ Sp R) (b : N ⟶ PSpace (Fin m)) [IsClosedImmersion (prod.lift f b)] (i : Fin m)

include f in
theorem patch_affine : IsAffineOpen (b ⁻¹ᵁ PSpace.chart i) := by
  have h := (PSpace.isAffineOpen_relChart (Sp R) i).preimage (prod.lift f b)
  change IsAffineOpen ((prod.lift f b ≫ prod.snd) ⁻¹ᵁ PSpace.chart i) at h
  rwa [prod.lift_snd] at h

def ratios (j : Fin m) : N.Raw := b.rawMap ((PSpace (Fin m)).rawOf _ (PSpace.ratio i j))

theorem reads_ratios {D : Type} [CommRing D] (x : N.pt D)
    (h : PSpace.InChart (b.pt x) i) (j : Fin m) :
    x.Reads (ratios b i j) (PSpace.normVec i (b.pt x) j) := by
  rw [ratios, ← Scheme.pt.reads_pt_iff, h.normVec_def]
  exact (b.pt x).rawMap_rawOf_appLE _ h _

/-- Relative version of the standard patch generation argument: unlike the
projective target, the base here need not be a field. -/
theorem patch_gen : AChart.Gen f (ratios b i) (b ⁻¹ᵁ PSpace.chart i) := by
  apply AChart.gen_of_descends f (patch_affine f b i) (ratios b i)
    (fun j => ((PSpace (Fin m)).regOn_rawOf _ (PSpace.ratio i j)).map b)
  intro C D _ _ t ht r u x hx
  have hc : PSpace.InChart (b.pt x) i := fun v _ => hx.mem v
  let y := PSpace.ofChart i (fun j => u j)
  have hy : y.map t = b.pt x := by
    dsimp only [y]
    rw [PSpace.map_ofChart]
    refine Eq.trans ?_ hc.ofChart_normVec
    congr 1
    funext j
    exact (hx.reads j.val).unique (reads_ratios b i x hc j.val)
  have hb : (Sp.pt r).map t = f.pt x := by
    apply Sp.ptEquiv.injective
    change ((Sp.pt r).map t).toRingHom = (f.pt x).toRingHom
    rw [Sp.toRingHom_map, Sp.toRingHom_pt, hx.base]
  let g := prod.lift (Sp.pt r).hom y.hom
  have : IsSchemeTheoreticallyDominant (Sp.map t) := dense_specMap _ ht
  have he : Sp.map t ≫ g = x.hom ≫ prod.lift f b := by
    apply prod.hom_ext <;> simp only [g, Category.assoc, prod.lift_fst, prod.lift_snd]
    · exact congrArg Scheme.pt.hom hb
    · exact congrArg Scheme.pt.hom hy
  obtain ⟨a,ha⟩ := IsSchemeTheoreticallyDominant.exists_lift _ _ _ _ he
  have haj : a ≫ b = y.hom := by
    simpa only [g, Category.assoc, prod.lift_snd] using ha =≫ prod.snd
  refine ⟨⟨a⟩, fun v => ?_, ?_⟩
  · change (a ≫ b) v ∈ PSpace.chart i
    rw [haj]
    have hy' : PSpace.InChart y i := PSpace.inChart_ofChart ..
    exact hy' trivial
  · apply Scheme.pt.ext
    change Sp.map t ≫ a = x.hom
    rw [← cancel_mono (prod.lift f b), Category.assoc, ha, he]

/-- A section of the modification chart is evaluated by a polynomial in
atlas coordinates and the ratios of one homogeneous vector. -/
theorem patch_poly (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (a : N ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion (prod.lift a b)]
    (c : Γ(N, b ⁻¹ᵁ PSpace.chart i)) :
    ∃ p : MvPolynomial (Fin k ⊕ Fin m) qbar,
      ∀ (t : N.pt qbar) (x : U →+* qbar) (Y : Fin m → qbar),
      (a.pt t).toRingHom = tensorEval x → PSpace.Rep (b.pt t) Y → Y i ≠ 0 →
      p.eval₂ (RingHom.id qbar) (Sum.elim (fun j => x (l j)) (fun j => Y j / Y i)) =
        t.eval (N.rawOf _ c) := by
  obtain ⟨q,hq⟩ := patch_gen a b i _ (N.regOn_rawOf _ c)
  obtain ⟨p,hp⟩ := relative_poly l hl q
  refine ⟨p,fun t x Y hx hY hi => ?_⟩
  have ht : PSpace.InChart (b.pt t) i := hY.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hi)
  have hr (j : Fin m) : t.Reads (ratios b i j) (Y j / Y i) := by
    have eq : Y j / Y i = PSpace.normVec i (b.pt t) j :=
      (div_eq_iff hi).mpr (by rw [mul_comm,hY.mul_normVec ht j])
    rw [eq]; exact reads_ratios b i t ht j
  rw [hp,← hx]
  exact ((t.reads_eval₂ a _ _ hr q).congr fun z => hq _ (ht (x := z) trivial)).eval.symm
end Projective

section Pullback
variable {N V : Scheme.{0}} (q : V ⟶ N) {G : N.Opens} (hG : IsAffineOpen G)
    (hV : IsAffineOpen (q ⁻¹ᵁ G))

/-- The algebra map really corresponds to the whole restriction of q. -/
theorem ring_square : ∃ r : Γ(N,G) →+* Γ(V,q ⁻¹ᵁ G),
    IsPullback hV.fromSpec (Sp.map r) q hG.fromSpec := by
  have sub : Set.range (hV.fromSpec ≫ q) ⊆ Set.range hG.fromSpec := by
    rw [hG.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    exact hV.generic_mem z
  let f := IsOpenImmersion.lift hG.fromSpec (hV.fromSpec ≫ q) sub
  have hf : f ≫ hG.fromSpec = hV.fromSpec ≫ q := IsOpenImmersion.lift_fac ..
  refine ⟨Sp.pre f, ?_⟩
  rw [Sp.map_pre]
  refine IsPullback.mk' hf.symm (fun _ _ _ ha _ => (cancel_mono hV.fromSpec).mp ha) ?_
  intro T a b he
  have ha : Set.range a ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    change q (a z) ∈ G
    rw [← Scheme.Hom.comp_apply,he]
    exact hG.generic_mem (b z)
  let t := IsOpenImmersion.lift hV.fromSpec a ha
  have ht : t ≫ hV.fromSpec = a := IsOpenImmersion.lift_fac ..
  refine ⟨t,ht,(cancel_mono hG.fromSpec).mp ?_⟩
  rw [Category.assoc,hf,← Category.assoc,ht,he]

theorem over_generic {r : Γ(N,G) →+* Γ(V,q ⁻¹ᵁ G)}
    (sq : IsPullback hV.fromSpec (Sp.map r) q hG.fromSpec)
    (φ : Γ(V,q ⁻¹ᵁ G) →+* qbar) :
    q.pt (hV.genericPt.map φ) = hG.genericPt.map (φ.comp r) := by
  rw [← Scheme.pt.pt_hom, ← Scheme.pt.pt_comp]
  change (hV.fromSpec ≫ q).pt (Sp.pt φ) = _
  rw [sq.w,Scheme.pt.pt_comp,Sp.map_pt,Sp.toRingHom_pt]
  rfl

theorem generic_inj {φ ψ : Γ(N,G) →+* qbar}
    (e : hG.genericPt.map φ = hG.genericPt.map ψ) : φ = ψ := by
  apply RingHom.ext
  intro a
  exact (((hG.generic_reads a).map φ).eval.symm.trans
    (by rw [e]; exact ((hG.generic_reads a).map ψ).eval))

end Pullback

section Patches
variable {N V : Scheme.{0}} {U : Type} [CommRing U] {k m : ℕ}
    (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (a : N ⟶ Sp (qbar ⊗[ℤ] U)) (b : N ⟶ PSpace (Fin m))
    [IsClosedImmersion (prod.lift a b)] (q : V ⟶ N) [IsFinite q] [Etale q]

include hl in
/-- Matrices and regular separating coordinates on each standard chart, with
arbitrary sufficiently large common dimensions. -/
theorem patch_table (i : Fin m) :
    ∃ n₀ l₀, ∀ n d, n₀ ≤ n → l₀ ≤ d →
      ∃ (v : Bool → Fin n → V.Raw)
        (C : Bool → Fin n → Fin d → Fin d → MvPolynomial (Fin k ⊕ Fin m) qbar),
      (∀ s j, V.RegOn (q ⁻¹ᵁ (b ⁻¹ᵁ PSpace.chart i)) (v s j)) ∧
      ∀ t : V.pt qbar, t.support ∈ q ⁻¹ᵁ (b ⁻¹ᵁ PSpace.chart i) →
        (∑ j, t.eval (v true j) * t.eval (v false j) = 1) ∧
        (∀ t' : V.pt qbar, q.pt t = q.pt t' → t ≠ t' →
          ∑ j, t.eval (v true j) * t'.eval (v false j) = 0) ∧
        ∀ (x : U →+* qbar) (Y : Fin m → qbar), (a.pt (q.pt t)).toRingHom = tensorEval x →
          PSpace.Rep (b.pt (q.pt t)) Y → Y i ≠ 0 →
          ∃ L : Fin d → qbar, L ≠ 0 ∧ ∀ s j z, t.eval (v s j) * L z =
            ∑ w, (C s j z w).eval₂ (RingHom.id qbar)
              (Sum.elim (fun j => x (l j)) (fun j => Y j / Y i)) * L w := by
  let G := b ⁻¹ᵁ PSpace.chart i
  have hG : IsAffineOpen G := patch_affine a b i
  have hV := hG.preimage q
  obtain ⟨r,sq⟩ := ring_square q hG hV
  have hfin : IsFinite (Sp.map r) := MorphismProperty.of_isPullback sq inferInstance
  have het : Etale (Sp.map r) := MorphismProperty.of_isPullback sq inferInstance
  let : Algebra Γ(N,G) Γ(V,q ⁻¹ᵁ G) := r.toAlgebra
  have : Module.Finite Γ(N,G) Γ(V,q ⁻¹ᵁ G) := (IsFinite.SpecMap_iff _).mp hfin
  have hre : r.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp het
  have : Algebra.FormallyUnramified Γ(N,G) Γ(V,q ⁻¹ᵁ G) := hre.formallyUnramified
  obtain ⟨n₀,l₀,tab⟩ := tables (A := Γ(N,G)) (B := Γ(V,q ⁻¹ᵁ G))
  refine ⟨n₀,l₀,fun n d hn hd => ?_⟩
  obtain ⟨v,L,C,h⟩ := tab n d hn hd
  choose P hP using fun s j z w => patch_poly b i l hl a (C s j z w)
  refine ⟨fun s j => V.rawOf _ (v s j),P, fun s j => V.regOn_rawOf _ _, ?_⟩
  intro t ht
  obtain ⟨φ,rfl⟩ := hV.exists_map_generic t (fun y =>
    (t.specializes_support y).mem_open (q ⁻¹ᵁ G).isOpen ht)
  have ev (ψ : Γ(V,q ⁻¹ᵁ G) →+* qbar) (c : Γ(V,q ⁻¹ᵁ G)) :
      (hV.genericPt.map ψ).eval (V.rawOf _ c) = ψ c := ((hV.generic_reads c).map ψ).eval
  obtain ⟨hL,he,hdia,horth⟩ := h φ
  refine ⟨by simp only [ev]; exact hdia,?_,?_⟩
  · intro t' ht' hne
    have hm : t'.support ∈ q ⁻¹ᵁ G := by
      change q t'.support ∈ G
      rw [← Scheme.pt.support_pt, ← ht', Scheme.pt.support_pt]
      exact ht
    obtain ⟨ψ,rfl⟩ := hV.exists_map_generic t' (fun y =>
      (t'.specializes_support y).mem_open (q ⁻¹ᵁ G).isOpen hm)
    simp only [ev]
    apply horth ψ _ (fun hφ => hne (congrArg hV.genericPt.map hφ))
    rw [over_generic q hG hV sq,over_generic q hG hV sq] at ht'
    exact generic_inj hG ht'
  · intro x Y hx hY hi
    refine ⟨_,hL,fun s j z => ?_⟩
    rw [ev,he]
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    rw [hP s j z w _ x Y hx hY hi,over_generic q hG hV sq]
    exact ((hG.generic_reads (C s j z w)).map (φ.comp r)).eval.symm
end Patches

#print axioms graph_targets
#print axioms patch_table

section Matrix
variable {X V N Z : Scheme.{0}} {U : Type} [CommRing U] {k m r n : ℕ}
    [TopologicalSpace.NoetherianSpace X] (π : X ⟶ Sp qbar) [LocallyOfFiniteType π]
    (W : X.Opens) (v : Fin r → X.Raw) (hv : ∀ i, X.RegOn W (v i))
    (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (j : X ⟶ V) [IsOpenImmersion j] (q : V ⟶ N) [IsFinite q] [Etale q]
    (p : N ⟶ Z) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]

omit [IsOpenImmersion j] in
include hv in
/-- Eliminate the extra coordinates on the part of the graph in chart i. -/
theorem witness_projection (f : X ⟶ Sp (qbar ⊗[ℤ] U)) (G : V.Opens)
    (t : Bool → Fin n → V.Raw) (ht : ∀ s a, V.RegOn G (t s a)) :
    ∃ H : Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n), ∀ x y u w,
      H.Holds (RingHom.id qbar) (Sum.elim x (Sum.elim y (Sum.elim u w))) ↔
      ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
        (j.pt z).support ∈ G ∧ (∀ i, z.eval (baseCoords l f i) = x i) ∧
        (∀ i, z.eval (v i) = y i) ∧ u = (fun i => (j.pt z).eval (t true i)) ∧
        w = (fun i => (j.pt z).eval (t false i)) := by
  let O := W ⊓ j ⁻¹ᵁ G
  have hO := (TopologicalSpace.noetherianSpace_iff_opens X).mp inferInstance O
  let s := fun c i => j.rawMap (t c i)
  obtain ⟨H,hH⟩ := projected_open π O hO
    (Sum.elim (baseCoords l f) (Sum.elim v (Sum.elim (s true) (s false)))) (by
      rintro (i | i | i | i)
      · exact baseCoords_reg _ _ O i
      · exact fun z hz => hv i z hz.1
      · exact fun z hz => (ht true i).map j z hz.2
      · exact fun z hz => (ht false i).map j z hz.2)
  refine ⟨H,fun x y u w => (hH _).trans ?_⟩
  constructor
  · rintro ⟨z,hz,⟨hw,hg⟩,he⟩
    refine ⟨z,hz,hw,by rw [Scheme.pt.support_pt]; exact hg,
      fun i => he (.inl i),fun i => he (.inr (.inl i)),?_,?_⟩
    · funext i
      rw [Scheme.pt.eval_pt]; exact (he (.inr (.inr (.inl i)))).symm
    · funext i
      rw [Scheme.pt.eval_pt]; exact (he (.inr (.inr (.inr i)))).symm
  · rintro ⟨z,hz,hw,hg,hx,hy,rfl,rfl⟩
    rw [Scheme.pt.support_pt] at hg
    refine ⟨z,hz,⟨hw,hg⟩,?_⟩
    rintro (i | i | i | i)
    · exact hx i
    · exact hy i
    · exact (Scheme.pt.eval_pt j z (t true i)).symm
    · exact (Scheme.pt.eval_pt j z (t false i)).symm

include hl hv in
/-- The shared homogeneous vector comes from the *unique modification
point* over the given atlas coordinates. Different graph values belong to
distinct points of the same finite étale fibre; they are not separate choices
of projective coordinates. No affine or finite assumption on p. -/
theorem projective_matrix (O : Z.Opens) [IsIso (p ∣_ O)]
    (hr : Set.range (j ≫ q ≫ p) ⊆ (O : Set Z))
    (b : N ⟶ PSpace (Fin m)) [IsClosedImmersion (prod.lift (p ≫ ι) b)] (hm : 0 < m)
    (hc : ((j ≫ q ≫ p) ≫ ι) ≫ scalarProjection U = π)
    (P : Projected qbar (Fin k ⊕ Fin r))
    (hP : ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔ ∃ z : X.pt qbar,
      π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
      (∀ i, z.eval (baseCoords l ((j ≫ q ≫ p) ≫ ι) i) = x i) ∧ ∀ i, z.eval (v i) = y i) :
    ∃ (n d : ℕ) (H : Fin m → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C : Fin m → Bool → Fin n → Fin d → Fin d → MvPolynomial (Fin k ⊕ Fin m) qbar),
      0 < n ∧ MatrixTest (RingHom.id qbar) P H C := by
  classical
  let f := (j ≫ q ≫ p) ≫ ι
  have uniq (x : Fin k → qbar) (z z' : X.pt qbar)
      (hz : π.pt z = Sp.pt (RingHom.id qbar)) (hz' : π.pt z' = Sp.pt (RingHom.id qbar))
      (hx : ∀ i, z.eval (baseCoords l f i) = x i)
      (hx' : ∀ i, z'.eval (baseCoords l f i) = x i) : q.pt (j.pt z) = q.pt (j.pt z') := by
    have he := baseCoords_ext l hl f π hc z z' hz hz' (fun i => (hx i).trans (hx' i).symm)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp]
    apply normalization_locus_pt j q p O hr z z'
    apply Scheme.pt.ext
    apply (cancel_mono ι).mp
    change (z.hom ≫ j ≫ q ≫ p) ≫ ι = (z'.hom ≫ j ≫ q ≫ p) ≫ ι
    have he' := congrArg Scheme.pt.hom he
    change z.hom ≫ (j ≫ q ≫ p) ≫ ι = z'.hom ≫ (j ≫ q ≫ p) ≫ ι at he'
    simpa only [Category.assoc] using he'
  choose n₀ d₀ tab using patch_table l hl (p ≫ ι) b q
  let n := Finset.univ.sup n₀ + 1
  let d := Finset.univ.sup d₀
  choose t C ht he using fun i => tab i n d
    (Nat.le_succ_of_le (Finset.le_sup (f := n₀) (Finset.mem_univ i)))
    (Finset.le_sup (f := d₀) (Finset.mem_univ i))
  choose H hH using fun i => witness_projection π W v hv l j f _ (t i) (ht i)
  refine ⟨n,d,H,C,Nat.succ_pos _,?_,?_,?_⟩
  · intro x i y u w h
    obtain ⟨z,_,_,hg,_,_,rfl,rfl⟩ := (hH i x y u w).mp h
    exact (he i _ hg).1
  · intro x i y u w y' u' w' h h' hne
    obtain ⟨z,hz,_,hg,hx,hy,rfl,rfl⟩ := (hH i x y u w).mp h
    obtain ⟨z',hz',_,_,hx',hy',rfl,rfl⟩ := (hH i x y' u' w').mp h'
    apply (he i _ hg).2.1 _ (uniq x z z' hz hz' hx hx')
    intro hj
    have eq : z = z' := Scheme.pt.ext ((cancel_mono j).mp (congrArg Scheme.pt.hom hj))
    subst z'
    exact hne (funext fun a => (hy a).symm.trans (hy' a))
  intro x
  by_cases h : ∃ y, P.Holds (RingHom.id qbar) (Sum.elim x y)
  · obtain ⟨y₀,hy₀⟩ := h
    obtain ⟨z₀,hz₀,_,hx₀,_⟩ := (hP x y₀).mp hy₀
    obtain ⟨i₀,hi₀⟩ := PSpace.exists_inChart (b.pt (q.pt (j.pt z₀)))
    let Y := PSpace.normVec i₀ (b.pt (q.pt (j.pt z₀)))
    have hY : PSpace.Rep (b.pt (q.pt (j.pt z₀))) Y := hi₀.rep
    refine ⟨Y,fun hz => one_ne_zero (hi₀.normVec_self.symm.trans (congrFun hz i₀)),?_⟩
    intro i hi y hy
    obtain ⟨z,hz,hw,hx,hy'⟩ := (hP x y).mp hy
    have hY' : PSpace.Rep (b.pt (q.pt (j.pt z))) Y := by
      rw [← uniq x z₀ z hz₀ hz hx₀ hx]; exact hY
    have hg : (j.pt z).support ∈ q ⁻¹ᵁ (b ⁻¹ᵁ PSpace.chart i) := by
      have mem := PSpace.inChart_iff.mp ((hY'.inChart_iff (i := i)).mpr
        (isUnit_iff_ne_zero.mpr hi))
      rw [Scheme.pt.support_pt,Scheme.pt.support_pt] at mem
      exact mem
    refine ⟨_,_,(hH i x y _ _).mpr ⟨z,hz,hw,hg,hx,hy',rfl,rfl⟩,?_⟩
    obtain ⟨r,hr',hr''⟩ := baseCoords_eval l f π hc z hz
    have hxr : x = (fun a => r (l a)) := funext fun a => (hx a).symm.trans (hr' a)
    rw [hxr]
    have hrb : ((p ≫ ι).pt (q.pt (j.pt z))).toRingHom = tensorEval r := by
      simpa only [f,Scheme.pt.pt_comp] using hr''
    obtain ⟨L,hL,hval⟩ := (he i _ hg).2.2 r Y hrb hY' hi
    refine ⟨L,hL,?_⟩
    intro s a c
    cases s <;> exact hval _ a c
  · refine ⟨fun _ => 1,fun hz => one_ne_zero (congrFun hz ⟨0,hm⟩),?_⟩
    exact fun _ _ y hy => False.elim (h ⟨y,hy⟩)
end Matrix

#print axioms projective_matrix

section Certificates
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Geometric atlas data used from Definition 3.1. The modification and cover
are viewed over the algebraic closure, with target over a number field. The
arrow lift on X records precisely the equivariance used for the target graph.
No coordinate tests, enumerators or bounds are part of these data. -/
def Certificate {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) : Prop :=
  ∃ (N : Scheme.{0}) (p : N ⟶ Z) (m : ℕ) (_ : 0 < m) (c : N ⟶ PSpace (Fin m))
    (_ : IsClosedImmersion (prod.lift p c)) (O : Z.Opens) (_ : Dense (O : Set Z))
    (_ : IsIso (p ∣_ O)) (V : Scheme.{0}) (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (_ : Surjective q) (X : Scheme.{0}) (j : X ⟶ V) (_ : IsOpenImmersion j),
    Set.range (j ≫ q ≫ p) ⊆ (O : Set Z) ∧
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F)
      (Y : Scheme.{0}) (ρ : Y ⟶ Sp F) (_ : Smooth ρ) (_ : IsIntegral Y)
      (_ : GeometricallyIrreducible ρ) (_ : ProjectiveEmbedding ρ)
      (g : X ⟶ Y) (_ : IsDominant g) (a : X ⟶ D.U) (h : pullback D.t a ⟶ X),
      0 < topologicalKrullDim Y ∧ HasSection ρ ∧
      g ≫ ρ = ((j ≫ q ≫ p) ≫ ι) ≫ scalarProjection U ≫
        Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom ∧
      a = ((j ≫ q ≫ p) ≫ ι) ≫ chartProjection T ∧
      h ≫ a = pullback.fst D.t a ≫ D.s ∧
      h ≫ ((j ≫ q ≫ p) ≫ ι) ≫ scalarProjection U =
        pullback.snd D.t a ≫ ((j ≫ q ≫ p) ≫ ι) ≫ scalarProjection U ∧
      h ≫ g = pullback.snd D.t a ≫ g

/-- Only positive-dimensional reduced saturated nodes in the chosen arithmetic
fibre whose geometric point set is cut out over K require certificates. -/
def Certificates : Prop :=
  ∀ (Z : Scheme.{0}) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z],
    (ι ≫ scalarProjection U) ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p →
    0 < topologicalKrullDim Z →
    (∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) →
    (∃ f : List (MvPolynomial (Fin k) K),
      NodeImage T ι (f.map (MvPolynomial.map (inclQbar K).toRingHom))) → Certificate T ι

private theorem closed_over_ambient {N Z S : Scheme.{0}} {m : ℕ} (p : N ⟶ Z)
    (c : N ⟶ PSpace (Fin m)) [IsClosedImmersion (prod.lift p c)]
    (ι : Z ⟶ S) [IsClosedImmersion ι] : IsClosedImmersion (prod.lift (p ≫ ι) c) := by
  have eq : prod.lift (p ≫ ι) c = prod.lift p c ≫ prod.map ι (𝟙 _) := by
    apply prod.hom_ext <;> simp
  have sq : IsPullback prod.fst (prod.map ι (𝟙 (PSpace (Fin m)))) ι prod.fst := by
    refine IsPullback.mk' (by simp) ?_ ?_
    · intro W x y h₁ h₂
      apply prod.hom_ext h₁
      simpa using congrArg (fun l => l ≫ prod.snd) h₂
    · intro W x y he
      refine ⟨prod.lift x (y ≫ prod.snd),prod.lift_fst ..,?_⟩
      apply prod.hom_ext <;> simp [he]
  have : IsClosedImmersion (prod.map ι (𝟙 (PSpace (Fin m)))) :=
    MorphismProperty.of_isPullback sq (inferInstanceAs (IsClosedImmersion ι))
  rw [eq]
  infer_instance

private theorem noetherian_open {R : Type} [CommRing R] [IsNoetherianRing R]
    {X V : Scheme.{0}} (j : X ⟶ V) [IsOpenImmersion j]
    (i : V ⟶ Sp R) [IsProper i] : TopologicalSpace.NoetherianSpace X := by
  have : AlgebraicGeometry.IsNoetherian (Sp R) := by
    change AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of R))
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have := QuasiCompact.compactSpace_of_compactSpace i
  have : AlgebraicGeometry.IsNoetherian V := by exact ⟨⟩
  exact j.isOpenEmbedding.isInducing.noetherianSpace

set_option maxHeartbeats 6000000 in
/-- Produce the actual search witnesses. In particular the two existential
projected graphs are constructed here, rather than supplied by the certificate. -/
theorem search_witness [Algebra (𝓞 K) U] {r : ℕ}
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (cover : Certificates T b)
    (u : Eqns k) (hu : Valid T b u) (hs : Saturated T u) (hst : GaloisStable K u)
    (hi : (points u).Infinite) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (n m l t : ℕ)
      (P : Projected qbar (Fin k ⊕ Fin t))
      (H : Fin m → Projected qbar (Fin k ⊕ Fin t ⊕ Fin n ⊕ Fin n))
      (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar),
      0 < n ∧ MatrixTest (RingHom.id qbar) P H C ∧ DominantTargets T F u P := by
  obtain ⟨Z,ι,hι,hred,hn⟩ := node_scheme T u
  have sat : ∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x :=
    fun x y hxy hy => (hn x).mp (hs x y hxy ((hn y).mpr hy))
  obtain ⟨f,hf⟩ := galois_equations K u hst
  have hk : NodeImage T ι (f.map (MvPolynomial.map (inclQbar K).toRingHom)) := by
    intro y
    rw [hf]
    exact hn y
  have := tensor_noetherian Q
  have hft : LocallyOfFiniteType (scalarProjection U) := by
    unfold scalarProjection
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (tensor_finite Q))
  have : IsSFT (ι ≫ scalarProjection U) := by exact {}
  let R : SchFT qbar := ⟨Z,ι ≫ scalarProjection U⟩
  have hz := PlaceFiber.node_over T b (Z := R) (ι := ι) rfl hn hu
  have hd := infinite_dimension R (node_infinite T b ι hu hi hn)
  obtain ⟨N,p,m,hm,c,hc,O,_,hO,V,q,hq,het,_,X,j,hj,hr,F,hF,_,Y,ρ,hsm,hint,hgi,e,
    g,hdom,a,h,hdim,hsec,hbase,ha,ha',hπ,hg⟩ := cover Z ι hz hd sat ⟨f,hk⟩
  have := closed_over_ambient p c ι
  have hp : IsProper p := by rw [← prod.lift_fst p c]; infer_instance
  have hy : IsProper ρ := by
    have := e.closed
    have : Finite e.ι := Finite.of_equiv _ e.index
    rw [← prod.lift_fst ρ e.j]
    infer_instance
  have := noetherian_open j (q ≫ p ≫ ι)
  let π := ((j ≫ q ≫ p) ≫ ι) ≫ scalarProjection U
  have hπft : LocallyOfFiniteType π := by unfold π; infer_instance
  have he : Etale (j ≫ q ≫ p) := by
    exact (normalization_locus j q p O hr).1
  rw [← Category.assoc ((j ≫ q ≫ p) ≫ ι)] at hbase
  obtain ⟨W,v,P,hv,ht,hP⟩ := graph_targets T π (j ≫ q ≫ p) ι hn rfl ρ e g hdim hsec
    hbase a ha h ha' hπ hg
  obtain ⟨n,l,H,C,hn',hmat⟩ := projective_matrix π W v hv T.l T.generate j q p ι O hr c hm rfl P hP
  exact ⟨F,hF,n,m,l,e.n,P,H,C,hn',hmat,ht⟩
end Certificates

#print axioms search_witness

section Algorithm
open Positive.Output
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceCodes
open scoped Classical
universe u v
set_option maxHeartbeats 15500000
set_option synthInstance.maxSize 6500

/-- Same finite input format as `PlaceRaw`. A certificate is never part of
`Input`: the promise concerns the interpretation, not data available to f. -/
inductive Admits (c : PlaceRaw.Input) : (List Word → Prop) → Prop where
  | chart (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (rep : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k) :
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
        (_ : Certificates T h.generic),
      Admits c (ExactList T t.present h.generic)

/-- The geometric implication supplies only the proof of search termination;
the computed batches themselves go through the original exact-list encoder. -/
theorem can_enumerate :
    Can (INPUT c : PlaceRaw.Input, ALL (R : List Word → Prop) (_ : Admits.{u,v} c R),
      FIND l : List Word, R l) := by
  have run := can_enumerate_targets
  eff_intro c R hR
  cases hR with
  | chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE cover =>
    eff_have data := PlaceRaw.can_unpack_input c K rows d w k r v p q E unitCode invCode rep
    · eff
    let := coefficients T
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    let Q := ofEquations T.l T.generate E hE
    eff_have gQ : getE Q.relation
    · eff_change getE E
      eff
    eff_have gs : getE (products rows)
    · eff_apply can_products K rows <;> eff
    eff_obtain a z m g L result (out) := run K (products rows) d w k D U A B T h.generic
      (coefficients_over T) h.generic_over h.nonzero v p q hv H.multiply hq r Q rfl
      (search_witness T h.generic Q cover)
    all_goals try eff
    have cat := ((exact_of_complete g h.generic_over result.1 result.2).generic
      h.generic_over).categorical h.generic_over
    eff_apply PlaceCodes.can_of_classes K (products rows) D F t.present h.generic U A B d k w T
      a m z g L result.2 cat
    all_goals eff

/-- Theorem 3.2 for the above atlas version of the certificate condition.
One partial recursive function works simultaneously for all interpretations. -/
theorem partrec_enumerate :
    ∃ f : PlaceRaw.Input →. List Word, Partrec f ∧
      ∀ c R, Admits.{u,v} c R → ∃ l ∈ f c, R l := by
  let P := fun c : PlaceRaw.Input => {R : List Word → Prop // Admits.{u,v} c R}
  have run : Can (INPUT c : PlaceRaw.Input, ALL h : P c, FIND l : List Word, h.val l) := by
    eff_intro c h
    eff_apply can_enumerate.{u,v} c h.val h.property
    eff
  obtain ⟨f,hf,good⟩ := (can_param_iff_partrec P (fun _ h l => h.val l)).mp run
  exact ⟨f,hf,fun c R h => good c ⟨R,h⟩⟩

#print axioms can_enumerate
#print axioms partrec_enumerate
end Algorithm
end
end Positive.Whole
