import SixExceptionalStep
import GenericEtale
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-!
# §6. Local projection sheets from a finite morphism

The sheet count at a branch point concerns just the points converging to that point,
not the degree of the global finite map. Isolate the point in a closed neighbourhood,
then use closedness, étale inverses and connectedness off the cut. No global labelling
of the analytic branches by continuous functions is necessary.

On a disconnected atlas the dimensions of the components need not agree. We
therefore use a different Noether normalization on each clopen component and
descend scalar extension through the open inclusions. Normality of completions
is still required, but only at the singular complex points.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Set Topology Filter CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Q478.Res.Glue.FibreNerve
open Positive.Active Positive.PathGeneration Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000

namespace Positive.TheoremSix
namespace LocalSheets

variable {T : Type} [TopologicalSpace T] [Plots T] [T2Space T] {k m : ℕ}
  {f : T → Cn k} {K : Set T}

private abbrev piece (f : T → Cn k) (K : Set T) (b : Cn k) := {z : T // z ∈ K ∧ f z = b}

/-- Choose inverse germs at the points of one fibre. Closedness prevents extra
points from entering the chosen piece, and Hausdorffness keeps distinct germs apart. -/
private theorem branches (hc : IsClosedMap f) (hK : IsClosed K) (b : Cn k)
    [Finite (piece f K b)] (hi : ∀ z : piece f K b, K ∈ 𝓝 z.val)
    (he : ∀ z : piece f K b, HolIsoAt f z.val) :
    ∃ g : piece f K b → Cn k → T, (∀ i, HolAt (g i) b) ∧
      ∀ᶠ c in 𝓝 b, ∃ e : piece f K b ≃ piece f K c, ∀ i, g i c = (e i).val := by
  classical
  have inv (i : piece f K b) : ∃ u : Cn k → T, HolAt u b ∧ u b = i.val ∧
      (∀ᶠ z in 𝓝 i.val, u (f z) = z) ∧ (∀ᶠ c in 𝓝 b, f (u c) = c) := by
    obtain ⟨u,hu,hl,hr⟩ := (he i).exists_inverse
    have eq : u (f i.val) = i.val := hl.self_of_nhds
    rw [i.property.2] at hu eq hr
    exact ⟨u,hu,eq,hl,hr⟩
  choose g hg h0 hl hr using inv
  have stay : ∀ᶠ c in 𝓝 b, ∀ i, g i c ∈ K ∧ f (g i c) = c := by
    apply eventually_all.mpr
    intro i
    exact ((hg i).continuousAt.eventually (show ∀ᶠ z in 𝓝 (g i b), z ∈ K by
      rw [h0]; exact hi i)).and (hr i)
  have inj : ∀ᶠ c in 𝓝 b, Function.Injective (fun i ↦ g i c) := by
    suffices h : ∀ᶠ c in 𝓝 b, ∀ i j, g i c = g j c → i = j from h.mono fun _ a _ _ ↦ a _ _
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact .of_forall fun _ _ ↦ hij
    by_contra! hn
    have heq := tendsto_nhds_unique_of_frequently_eq (hg i).continuousAt.tendsto
      (hg j).continuousAt.tendsto (hn.mono fun _ h ↦ h.1)
    exact hij (Subtype.ext (by rw [← h0 i, ← h0 j]; exact heq))
  have sur := hc.eventually_nhds_fiber (p := fun z ↦ z ∈ K → ∃ i, g i (f z) = z) b (by
    intro z hz
    by_cases h : z ∈ K
    · let i : piece f K b := ⟨z,h,hz⟩
      exact (hl i).mono fun _ h' _ ↦ ⟨i,h'⟩
    · filter_upwards [hK.isOpen_compl.mem_nhds h] with _ hn hy using (hn hy).elim)
  refine ⟨g,hg,?_⟩
  filter_upwards [stay,inj,sur] with c h1 h2 h3
  let a (i : piece f K b) : piece f K c := ⟨g i c,h1 i⟩
  have bij : Function.Bijective a := by
    refine ⟨fun _ _ h ↦ h2 (congrArg Subtype.val h),fun z ↦ ?_⟩
    obtain ⟨i,hi⟩ := h3 z.val z.property.2 z.property.1
    rw [z.property.2] at hi
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨Equiv.ofBijective a bij, fun _ ↦ rfl⟩

omit [Plots T] in
/-- Isolate one point of the central fibre, even when that fibre has other points.
All nearby fibres restricted to the closed neighbourhood shrink to the chosen point. -/
private theorem isolate [RegularSpace T] (hc : IsClosedMap f) (x : T)
    (hf : (f ⁻¹' {f x}).Finite) :
    ∃ K ∈ 𝓝 x, IsClosed K ∧ ∀ W ∈ 𝓝 x, ∀ᶠ b in 𝓝 (f x), ∀ i : piece f K b, i.val ∈ W := by
  have hx : x ∈ ((f ⁻¹' {f x}) \ {x})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨K,hK,closed,sub⟩ := exists_mem_nhds_isClosed_subset
    ((show (f ⁻¹' {f x} \ {x}).Finite from hf.sdiff).isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨K,hK,closed,fun W hW ↦ ?_⟩
  have h := hc.eventually_nhds_fiber (p := fun z ↦ z ∈ K → z ∈ W) (f x) (by
    intro z hz
    by_cases h : z ∈ K
    · have e : z = x := by by_contra hn; exact sub h ⟨hz,hn⟩
      subst z
      filter_upwards [hW] with _ h _ using h
    · filter_upwards [closed.isOpen_compl.mem_nhds h] with _ hn hy using (hn hy).elim)
  exact h.mono fun _ a i ↦ a _ i.property.2 i.property.1

/-- The finite-sheet test from a closed map with finite fibres. The degree is
local; the labelling need only be holomorphic locally up to permutation. -/
theorem of_closed [RegularSpace T] {e : T → Cn m} {R : Set T} (x : T)
    (base : Cn m → Cn k) (sep : Cn m → ℂ) (cut : Cn k → ℂ)
    (he : ∀ z, HolAt e z) (hb : AnalyticAt ℂ base (e x)) (hs : AnalyticAt ℂ sep (e x))
    (ha : ∀ b, AnalyticAt ℂ cut b) (hw : base ∘ e = f)
    (hc : IsClosedMap f) (hcont : Continuous f) (hf : ∀ b, (f ⁻¹' {b}).Finite)
    (hl : HolLarge {b | cut b ≠ 0}) (hd : Dense {z | cut (f z) ≠ 0})
    (het : ∀ z, cut (f z) ≠ 0 → z ∈ R ∧ HolIsoAt f z)
    (hinj : ∀ z w, cut (f z) ≠ 0 → f z = f w → sep (e z) = sep (e w) → z = w) :
    ∃ d, ∃ p : FiniteProjection e R x k d, p.base = base := by
  classical
  let S := {b | cut b ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (continuous_iff_continuousAt.mpr
    fun b ↦ (ha b).continuousAt) continuous_const
  obtain ⟨K,hK,closed,small⟩ := isolate hc x (hf _)
  let fin (b : Cn k) : Finite (piece f K b) :=
    ((hf b).subset (show {z | z ∈ K ∧ f z = b} ⊆ f ⁻¹' {b} from fun _ h ↦ h.2)).to_subtype
  obtain ⟨U,op,mem,sub,conn⟩ := hl.locally_connected (f x)
    (small (interior K) (interior_mem_nhds.mpr hK))
  have good (b) (h : b ∈ U ∩ S) (i : piece f K b) : i.val ∈ R ∧ HolIsoAt f i.val :=
    het i.val (by rw [i.property.2]; exact h.2)
  have germs (b) (h : b ∈ U ∩ S) := branches (K := K) hc closed b
    (fun i ↦ mem_interior_iff_mem_nhds.mp (sub h.1 i)) (fun i ↦ (good b h i).2)
  have count : ContinuousOn (fun b ↦ Nat.card (piece f K b)) (U ∩ S) := by
    intro b h
    obtain ⟨_,_,near⟩ := germs b h
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [near] with c hc
    exact Nat.card_congr hc.choose.symm
  obtain ⟨b₀,h₀⟩ := conn.nonempty
  let d := Nat.card (piece f K b₀)
  let E (b) (h : b ∈ U ∩ S) : Fin d ≃ piece f K b :=
    (Finite.equivFinOfCardEq (conn.isPreconnected.constant count h h₀)).symm
  let sheet (b) (i : Fin d) := if h : b ∈ U ∩ S then (E b h i).val else x
  have eq (b) (h : b ∈ U ∩ S) (i) : sheet b i = (E b h i).val := dite_eq_left h
  have w (z) : base (e z) = f z := congrFun hw z
  refine ⟨d, {
    base := base, sep := sep, cut := cut, baseHol := hb, sepHol := hs
    cutHol := ha _, dense := ?_, sheet := sheet, shrink := ?_, covers := ?_, regular := ?_ }, rfl⟩
  · simp only [w]
    exact .of_forall hd
  · simp only [w]
    intro W hW
    filter_upwards [op.mem_nhds mem,small W hW] with b hu hv hs i
    rw [eq b ⟨hu,hs⟩]
    exact hv _
  · simp only [w]
    filter_upwards [hK,hcont.continuousAt.preimage_mem_nhds (op.mem_nhds mem)] with z hz hu hs
    have h : f z ∈ U ∩ S := ⟨hu,hs⟩
    obtain ⟨i,hi⟩ := (E (f z) h).surjective (⟨z,hz,rfl⟩ : piece f K (f z))
    exact ⟨i,(eq _ h i).trans (congrArg Subtype.val hi)⟩
  · simp only [w]
    filter_upwards [op.mem_nhds mem] with b hu hs
    have h : b ∈ U ∩ S := ⟨hu,hs⟩
    obtain ⟨g,hg,near⟩ := germs b h
    refine ⟨fun i ↦ ?_,?_,fun i ↦ g (E b h i),fun i ↦ ?_,?_⟩
    · rw [eq b h]; exact ⟨(good _ h _).1,(E b h i).property.2⟩
    · intro i j hij
      simp only [eq b h] at hij
      apply (E b h).injective
      exact Subtype.ext (hinj _ _ (by rw [(E b h i).property.2]; exact hs)
        ((E b h i).property.2.trans (E b h j).property.2.symm) hij)
    · exact ⟨(hg _).continuousAt, ((he _).comp (hg _)).analyticAt⟩
    · filter_upwards [near,(op.inter ho).mem_nhds h] with c near' hc
      obtain ⟨a,ea⟩ := near'
      refine ⟨((E b h).trans a).trans (E c hc).symm,fun i ↦ ?_⟩
      rw [ea,eq c hc]
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply]

local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "Caff" n:max => 𝔸(Fin n; Sp ℂ)
local notation "E₀" n:max => AffineSpace.anHomeomorph (Fin n) s₀

section Coordinates
variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ}

private abbrev valAt (z : X.pt ℂ) : Γ(X, ⊤) →+* ℂ := (X.toSpecΓ.pt z).toRingHom

private theorem valAt_map (g : X ⟶ Y) (z : X.pt ℂ) (r : Γ(Y, ⊤)) :
    valAt z (g.appTop r) = valAt (g.pt z) r := by
  have e : valAt (g.pt z) = (valAt z).comp g.appTop.hom := by
    unfold valAt
    rw [← Scheme.pt.pt_comp, Scheme.toSpecΓ_naturality, Scheme.pt.pt_comp]
    erw [Sp.map_pt g.appTop.hom, Sp.toRingHom_pt]
  rw [e]; rfl

private theorem mem_open (z : X.pt ℂ) (r : Γ(X, ⊤)) :
    z.support ∈ X.basicOpen r ↔ valAt z r ≠ 0 := by
  rw [← Scheme.toSpecΓ_preimage_basicOpen]
  change X.toSpecΓ z.support ∈ PrimeSpectrum.basicOpen r ↔ _
  erw [← Scheme.pt.support_pt, PrimeSpectrum.mem_basicOpen, Sp.support_asIdeal_field]
  rfl

private def evaluate (r : Γ(Caff m, ⊤)) (a : Cn m) := valAt ((E₀ m).symm a).val r

private theorem analytic_eval (r : Γ(Caff m, ⊤)) (a : Cn m) :
    AnalyticAt ℂ (evaluate r) a := by
  have h : HolAt (fun z : Cn m ↦ ((E₀ m).symm z).val) a :=
    regAt_subtype_val.comp (AffineSpace.regAt_anHomeomorph_symm s₀ a)
  exact ((Sp.regAt_toRingHom_apply _ r).comp (((Caff m).toSpecΓ.regAt_pt _).comp h)).analyticAt

private theorem eval_apply (r : Γ(Caff m, ⊤)) (x : (Caff m ↘ Sp ℂ).An s₀) :
    evaluate r ((E₀ m) x) = valAt x.val r := by
  simp only [evaluate,Homeomorph.symm_apply_apply]

private theorem finite_fibres (g : X ⟶ Caff k) [IsFinite g] (w : g ≫ (Caff k ↘ Sp ℂ) = π)
    (b : Cn k) : (((E₀ k) ∘ g.an w) ⁻¹' {b}).Finite := by
  have := g.finite_pointsFiber ((E₀ k).symm b).val
  let ι (z : ↥(((E₀ k) ∘ g.an w) ⁻¹' {b})) : {x : X.pt ℂ // g.pt x = ((E₀ k).symm b).val} :=
    ⟨z.val.val,congrArg Subtype.val ((E₀ k).eq_symm_apply.mpr z.property)⟩
  apply Finite.of_injective ι
  intro z w e
  have h := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext h)

/-- A principal open with dense inverse image and separated étale fibres suffices.
Here both the cut and the separator are actual algebraic sections. -/
private theorem of_basicOpen [LocallyOfFinitePresentation π]
    (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (q : Caff m ⟶ Caff k) (hq : q ≫ (Caff k ↘ Sp ℂ) = (Caff m ↘ Sp ℂ))
    [IsFinite (t ≫ q)] (r : Γ(Caff k, ⊤)) (s : Γ(Caff m, ⊤))
    (hd : Dense ((t ≫ q) ⁻¹' ↑((Caff k).basicOpen r)))
    (het : ∀ z, (t ≫ q) z ∈ (Caff k).basicOpen r → (t ≫ q).EtaleAt z)
    (hinj : ∀ z w : X.pt ℂ, (t ≫ q) z.support ∈ (Caff k).basicOpen r →
      (t ≫ q).pt z = (t ≫ q).pt w → valAt (t.pt z) s = valAt (t.pt w) s → z = w)
    (x : π.An s₀) : AlgebraicProjectionAt t ht (locus π.smoothLocus.ι π s₀) x := by
  let g := t ≫ q
  have wo : g ≫ (Caff k ↘ Sp ℂ) = π := by rw [show g = t ≫ q from rfl, Category.assoc,hq,ht]
  let f := (E₀ k) ∘ g.an wo
  let e := (E₀ m) ∘ t.an ht
  let B := (E₀ k) ∘ q.an hq ∘ (E₀ m).symm
  have he (z) : HolAt e z := (AffineSpace.regAt_anHomeomorph _).comp (t.regAt_an ht z)
  have hb : AnalyticAt ℂ B (e x) :=
    ((AffineSpace.regAt_anHomeomorph _).comp ((q.regAt_an hq _).comp
      (AffineSpace.regAt_anHomeomorph_symm s₀ (e x)))).analyticAt
  have hw : B ∘ e = f := by
    funext z
    simp only [B,e,f,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact congrArg (E₀ k) (Subtype.ext (Scheme.pt.pt_comp t q z.val).symm)
  have emb : Topology.IsEmbedding e := (E₀ m).isEmbedding.comp (t.isEmbedding_an ht)
  have : T3Space (π.An s₀) := emb.t3Space
  have prop : IsProperMap f := (E₀ k).isProperMap.comp (g.isProperMap_an wo)
  have mem (z : π.An s₀) : evaluate r (f z) ≠ 0 ↔ g z.val.support ∈ (Caff k).basicOpen r := by
    rw [show f z = (E₀ k) (g.an wo z) from rfl,eval_apply,← mem_open]
    exact (Scheme.pt.support_pt g z.val).symm ▸ Iff.rfl
  have dense : Dense {z | evaluate r (f z) ≠ 0} := by
    refine (π.dense_anSupport_open s₀ (((Caff k).basicOpen r).isOpen.preimage g.continuous) hd).mono ?_
    exact fun z hz ↦ (mem z).mpr hz
  have large : HolLarge {b | evaluate r b ≠ 0} := by
    let a (b : Cn k) := ((E₀ k).symm b).val
    have ha (b) : HolAt a b := regAt_subtype_val.comp (AffineSpace.regAt_anHomeomorph_symm s₀ b)
    have eq : {b | evaluate r b ≠ 0} = {b | (a b).support ∈ (Caff k).basicOpen r} :=
      Set.ext fun b ↦ (mem_open (a b) r).symm
    rw [eq]
    have : Nonempty (π.An s₀) := ⟨x⟩
    obtain ⟨z,hz⟩ := dense.nonempty
    apply HolLarge.scheme_preimage ha ((Caff k).basicOpen r).isOpen
    exact Scheme.pt.dense_hol_preimage ha ((Caff k).basicOpen r).isOpen (eq ▸ (show {b | evaluate r b ≠ 0}.Nonempty from ⟨f z,hz⟩))
  have good (z : π.An s₀) (hz : evaluate r (f z) ≠ 0) :
      z ∈ locus π.smoothLocus.ι π s₀ ∧ HolIsoAt f z := by
    have et := het _ ((mem z).mp hz)
    constructor
    · have sm : π.SmoothAt z.val.support := by
        have h := et.smoothAt.comp ((Caff k ↘ Sp ℂ).smoothAt _)
        rw [wo] at h
        exact h
      change z.val.support ∈ range π.smoothLocus.ι
      rw [π.smoothLocus.range_ι]
      exact Scheme.Hom.mem_smoothLocus.mpr sm.2
    · have iso : HolIsoAt (E₀ k) (g.an wo z) :=
        ⟨AffineSpace.regAt_anHomeomorph _,(E₀ k).symm,
          AffineSpace.regAt_anHomeomorph_symm s₀ _,
          .of_forall fun _ ↦ (E₀ k).symm_apply_apply _, .of_forall fun _ ↦ (E₀ k).apply_symm_apply _⟩
      exact iso.comp (et.holIsoAt_an wo)
  have inj (z w : π.An s₀) (hz : evaluate r (f z) ≠ 0) (h : f z = f w)
      (hs : evaluate s (e z) = evaluate s (e w)) : z = w := by
    simp only [e,Function.comp_apply,eval_apply] at hs
    exact Subtype.ext (hinj z.val w.val ((mem z).mp hz)
      (congrArg Subtype.val ((E₀ k).injective h)) hs)
  obtain ⟨d,p,hp⟩ := of_closed x B (evaluate s) (evaluate r) he hb (analytic_eval _ _)
    (analytic_eval _) hw prop.isClosedMap prop.continuous (finite_fibres g wo) large dense good inj
  exact ⟨k,d,q,hq,inferInstance,p,.of_forall (congrFun hp)⟩

/-- Finite avoidance for pairs of complex evaluations. Along an integral pencil
of sections each pair rules out at most one integer. -/
private theorem separate {A I : Type} [CommRing A] [Finite I] (a b : I → A →+* ℂ)
    (h : ∀ i, a i ≠ b i) : ∃ r : A, ∀ i, a i r ≠ b i r := by
  classical
  suffices aux : ∀ F : Set I, F.Finite → ∃ r : A, ∀ i ∈ F, a i r ≠ b i r by
    simpa using aux univ (finite_univ)
  intro F hF
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i F hi hF ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨r,hr⟩ : ∃ r, a i r ≠ b i r := by
      by_contra! hn
      exact h i (RingHom.ext hn)
    let bad (j : I) := {n : ℕ | a j (s + n * r) = b j (s + n * r)}
    have few (j) (hj : j ∈ insert i F) : (bad j).Subsingleton := by
      intro n hn m hm
      simp only [bad,mem_ofPred_eq,map_add,map_mul,map_natCast] at hn hm
      have mul : ((n : ℂ) - m) * (a j r - b j r) = 0 := by linear_combination hn - hm
      rcases mul_eq_zero.mp mul with eq|eq
      · exact_mod_cast sub_eq_zero.mp eq
      have e := sub_eq_zero.mp eq
      rcases hj with rfl|hj
      · exact (hr e).elim
      rw [e] at hn
      exact (hs j hj (add_right_cancel hn)).elim
    obtain ⟨n,hn⟩ := ((hF.insert i).biUnion fun j hj ↦ (few j hj).finite).exists_notMem
    exact ⟨s + n * r,fun j hj e ↦ hn (mem_iUnion₂.mpr ⟨j,hj,e⟩)⟩

open TopologicalSpace

/-- Simultaneously separate the two maps on a base open. On every irreducible
component where the maps differ on a complex point, choose just one such pair.
Its separating section gives a proper collision locus on that component. -/
private theorem avoid_collisions {P : Scheme.{0}} [NoetherianSpace P] [IsAffine X]
    [IrreducibleSpace Y] (p : P ⟶ Y) [IsFinite p] (a b : P ⟶ X) :
    ∃ (s : Γ(X, ⊤)) (V : Y.Opens), genericPoint Y ∈ V ∧
      ∀ z : P.pt ℂ, p z.support ∈ V → valAt (a.pt z) s = valAt (b.pt z) s → a.pt z = b.pt z := by
  classical
  let F := {C ∈ irreducibleComponents P | ∃ z : P.pt ℂ, z.support ∈ C ∧ a.pt z ≠ b.pt z}
  have hF : F.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h ↦ h.1
  have : Finite ↥F := hF.to_subtype
  choose w hw hne using fun C : ↥F ↦ C.property.2
  obtain ⟨s,hs⟩ := separate (fun C ↦ valAt (a.pt (w C))) (fun C ↦ valAt (b.pt (w C))) (by
    intro C e
    exact hne C (X.toSpecΓ.pt_injective (Sp.ptEquiv.injective e)))
  let U := P.basicOpen (a.appTop s - b.appTop s)
  have mem (z : P.pt ℂ) : z.support ∈ U ↔ valAt (a.pt z) s ≠ valAt (b.pt z) s := by
    rw [mem_open, map_sub,valAt_map,valAt_map,sub_ne_zero]
  let B := ⋃ C ∈ F, C ∩ (U : Set P)ᶜ
  have closed : IsClosed B := hF.isClosed_biUnion fun C hC ↦
    (isClosed_of_mem_irreducibleComponents C hC.1).inter U.isOpen.isClosed_compl
  refine ⟨s,⟨(p '' B)ᶜ,(p.isClosedMap _ closed).isOpen_compl⟩,?_,?_⟩
  · rintro ⟨z,hz,hp⟩
    obtain ⟨C,hC,hzC,hzU⟩ := mem_iUnion₂.mp hz
    have hg := hC.1.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC.1)
    have hm := p.isDiscrete_preimage_singleton (genericPoint Y)
    have sp := hg.specializes hzC
    have eq := sp.map p.continuous
    rw [hp] at eq
    have h := hm.eq_of_specializes sp (eq.antisymm (genericPoint_specializes _)).eq hp
    rw [← h] at hzU
    exact hzU ((hg.specializes (hw ⟨C,hC⟩)).mem_open U.isOpen ((mem _).mpr (hs _)))
  · intro z hz he
    by_contra hne'
    have hC : irreducibleComponent z.support ∈ F :=
      ⟨irreducibleComponent_mem_irreducibleComponents _,z,mem_irreducibleComponent,hne'⟩
    exact hz ⟨z.support,mem_iUnion₂.mpr ⟨_,hC,mem_irreducibleComponent,fun h ↦ (mem z).mp h he⟩,rfl⟩

/-- For a finite map in characteristic zero, discard the branch image and the
collision image, then take one principal neighbourhood of the generic point. -/
private theorem good_open [AlgebraicGeometry.IsReduced X] [IsAffine X]
    (g : X ⟶ Caff k) [IsFinite g]
    (dom : ∀ C ∈ irreducibleComponents X, Dense (g '' C)) :
    ∃ (r : Γ(Caff k, ⊤)) (s : Γ(X, ⊤)), Dense (g ⁻¹' ↑((Caff k).basicOpen r)) ∧
      (∀ z, g z ∈ (Caff k).basicOpen r → g.EtaleAt z) ∧
      ∀ z w : X.pt ℂ, g z.support ∈ (Caff k).basicOpen r →
        g.pt z = g.pt w → valAt z s = valAt w s → z = w := by
  let a := pullback.fst g g
  let b := pullback.snd g g
  let p := a ≫ g
  have : IsLocallyNoetherian (Caff k) := LocallyOfFiniteType.isLocallyNoetherian (Caff k ↘ Sp ℂ)
  have : LocallyOfFinitePresentation g :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsLocallyNoetherian (pullback g g) := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsAffine (pullback g g) := isAffine_of_isAffineHom p
  have : AlgebraicGeometry.IsNoetherian (pullback g g) := {}
  obtain ⟨s,V,hV,sep⟩ := avoid_collisions p a b
  let W : (Caff k).Opens := ⟨(g '' (g.etaleLocus : Set X)ᶜ)ᶜ,
    (g.isClosedMap _ g.etaleLocus.isOpen.isClosed_compl).isOpen_compl⟩
  have hW : genericPoint (Caff k) ∈ W := by
    rintro ⟨z,hz,hez⟩
    have hm : IsMax (g z) := by rw [hez]; exact fun y _ ↦ genericPoint_specializes y
    exact hz (g.etaleAt_of_quasiFiniteAt_isMax (Caff k ↘ Sp ℂ) (g.fpAt z) (g.quasiFiniteAt z)
      (g.strictMono_of_locallyQuasiFinite.isMax_of_apply hm) hm)
  obtain ⟨r,hr,hr'⟩ := (isAffineOpen_top (Caff k)).exists_basicOpen_le
    (V := V ⊓ W) ⟨_,hV,hW⟩ trivial
  refine ⟨r,s,?_,?_,?_⟩
  · apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := X))).mono
    intro z hz
    have hm := g.isMax_of_dominant_components dom z (Scheme.isMax_iff_generic.mpr hz)
    have hsp : g z ⤳ genericPoint (Caff k) := hm (genericPoint_specializes _)
    exact hsp.mem_open ((Caff k).basicOpen r).isOpen hr'
  · intro z hz
    by_contra hn
    exact (hr hz).2 ⟨z,hn,rfl⟩
  · intro z w hz he hs
    have pb := IsPullback.of_hasPullback g g
    let u := pb.ptLift z w he
    have f : a.pt u = z := pb.ptLift_fst ..
    have h : b.pt u = w := pb.ptLift_snd ..
    have hi : p u.support ∈ V := by
      rw [show p u.support = g (a u.support) from rfl, ← Scheme.pt.support_pt, f]
      exact (hr hz).1
    have hh := sep u hi (by rw [f,h]; exact hs)
    rwa [f,h] at hh

/-- The only condition on a finite projection of a reduced affine scheme is that
all irreducible components dominate the base. No étale open or separator is input. -/
theorem of_dominant_components [AlgebraicGeometry.IsReduced X] [LocallyOfFinitePresentation π]
    (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (g : X ⟶ Caff k) [IsFinite g] (hg : g ≫ (Caff k ↘ Sp ℂ) = π)
    (dom : ∀ C ∈ irreducibleComponents X, Dense (g '' C)) (x : π.An s₀) :
    AlgebraicProjectionAt t ht (locus π.smoothLocus.ι π s₀) x := by
  have : IsAffine X := isAffine_of_isAffineHom t
  obtain ⟨r,s,hd,het,hi⟩ := good_open g dom
  have sur : Function.Surjective t.appTop := (IsClosedImmersion.isAffine_surjective_of_isAffine t).2
  obtain ⟨s',hs⟩ := sur s
  choose v hv using fun i : Fin k ↦ sur (g.appTop (AffineSpace.coord (Sp ℂ) i))
  let q := AffineSpace.homOfVector (Caff m ↘ Sp ℂ) v
  have hq : q ≫ (Caff k ↘ Sp ℂ) = (Caff m ↘ Sp ℂ) := AffineSpace.homOfVector_over ..
  have eq : t ≫ q = g := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc,hq,ht,hg]
    · intro i
      rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.homOfVector_appTop_coord]
      exact hv i
  have : IsFinite (t ≫ q) := eq.symm ▸ inferInstanceAs (IsFinite g)
  apply of_basicOpen t ht q hq r s' _ _ _ x
  · rwa [eq]
  · rwa [eq]
  · rw [eq]
    intro z w hz he e
    rw [← valAt_map,← valAt_map,hs] at e
    exact hi z w hz he e

/-- Noether normalization of an integral affine complex scheme as a morphism
of schemes over `ℂ`, including the zero-dimensional case. -/
private theorem normalization [AlgebraicGeometry.IsIntegral X] [IsAffine X]
    (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] :
    ∃ (n : ℕ) (g : X ⟶ Caff n), g ≫ (Caff n ↘ Sp ℂ) = π ∧ IsFinite g ∧ IsDominant g := by
  let A := Γ(X, ⊤)
  let j : Sp A ⟶ X := X.isoSpec.inv
  let := (Sp.pre (j ≫ π)).toAlgebra
  have hπ : Sp.map (algebraMap ℂ A) = j ≫ π := Sp.map_pre _
  have : Algebra.FiniteType ℂ A := by
    have hf : LocallyOfFiniteType (Sp.map (algebraMap ℂ A)) := by rw [hπ]; infer_instance
    exact RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf)
  obtain ⟨n,u,hu,hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let f := Sp.map u.toRingHom
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr hf
  have : IsDominant f := ⟨(hf.to_isIntegral.comap_surjective hu).denseRange⟩
  let e := AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)
  refine ⟨n,X.isoSpec.hom ≫ f ≫ e.inv,?_,inferInstance,inferInstance⟩
  rw [Category.assoc,Category.assoc,AffineSpace.SpecIso_inv_over]
  have h : u.toRingHom.comp MvPolynomial.C = algebraMap ℂ A := RingHom.ext fun a ↦ u.commutes a
  change X.isoSpec.hom ≫ Sp.map u.toRingHom ≫ Sp.map MvPolynomial.C = _
  rw [← Sp.map_comp,h,hπ,show j = X.isoSpec.inv from rfl,Iso.hom_inv_id_assoc]

/-- Any closed affine embedding of an integral finite-type complex scheme
admits the projection test at every point, not only the singular ones. -/
theorem of_integral [AlgebraicGeometry.IsIntegral X] [LocallyOfFinitePresentation π]
    (t : X ⟶ Caff m) [IsClosedImmersion t] (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (x : π.An s₀) : AlgebraicProjectionAt t ht (locus π.smoothLocus.ι π s₀) x := by
  have : IsAffine X := isAffine_of_isAffineHom t
  obtain ⟨k,g,hg,_,_⟩ := normalization π
  refine of_dominant_components t ht g hg ?_ x
  intro C hC
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
  rw [hC, image_univ]
  exact g.denseRange

end Coordinates

section Components
variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFinitePresentation π]

/-- Every point specializes to a complex point. The stalk there is a domain by
smoothness or descent from its completion. The local spectrum then handles all
generizations, without assuming that the whole scheme is integral or reduced. -/
theorem stalk_domains
    (hn : ∀ x ∉ locus π.smoothLocus.ι π s₀, let A := localCompletion (X.Os x.val.support)
                                            IsDomain A ∧ IsIntegrallyClosed A)
    (z : X) : IsDomain (X.Os z) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨x,hx⟩ := π.exists_geom_of_locallyClosed s₀
    ((singleton_nonempty z).closure) isClosed_closure.isLocallyClosed
  have : IsDomain (X.Os x.val.support) := by
    by_cases h : x ∈ locus π.smoothLocus.ι π s₀
    · change x.val.support ∈ range π.smoothLocus.ι at h
      rw [π.smoothLocus.range_ι] at h
      have sm : π.SmoothAt x.val.support := ⟨π.fpAt _,Scheme.Hom.mem_smoothLocus.mp h⟩
      exact sm.isDomain
    · obtain ⟨_,_⟩ := hn x h
      exact (normal_of_completion (X.Os x.val.support)).1
  let j : Sp (X.Os x.val.support) ⟶ X := (X.ptOs x.val.support).hom
  have hz : z ∈ range j := by
    rw [show range j = _ from Scheme.range_fromSpecStalk (X := X) (x := x.val.support)]
    exact specializes_iff_mem_closure.mpr hx
  obtain ⟨a,rfl⟩ := hz
  exact (j.faithfullyFlat_mapOs a).injective.isDomain _

/-- Restricting to an open does not change either the maximal ideal or the
completed local ring. This transports normality, not an ascent theorem. -/
private theorem restrict_completion (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    (h : IsDomain (localCompletion (X.Os (j y))) ∧
      IsIntegrallyClosed (localCompletion (X.Os (j y)))) :
    IsDomain (localCompletion (Y.Os y)) ∧ IsIntegrallyClosed (localCompletion (Y.Os y)) := by
  have sur := (j.bijective_mapOs_flat y).surjective
  obtain ⟨e,_⟩ := completionEquiv_of_faithfullyFlat (j.mapOs y) (j.faithfullyFlat_mapOs y) _ _
    (IsLocalRing.map_maximalIdeal_of_surjective _ sur) (by
      intro b
      obtain ⟨a,rfl⟩ := sur b
      exact ⟨a,by rw [sub_self]; exact Ideal.zero_mem _⟩)
  obtain ⟨_,_⟩ := h
  have hd : IsDomain (localCompletion (Y.Os y)) := e.symm.injective.isDomain _
  exact ⟨hd,IsIntegrallyClosed.of_equiv e⟩

private theorem scalar_of_open_cover {B : Type} [TopologicalSpace B] {e : B → Cn m} {R : Set B}
    (h : ∀ x : B, ∃ (S : Type) (_ : TopologicalSpace S) (j : S → B),
      IsOpenEmbedding j ∧ x ∈ range j ∧ ScalarRemovable (e ∘ j) (j ⁻¹' R)) :
    ScalarRemovable e R := by
  intro x u C hu
  obtain ⟨S,_,j,hj,⟨y,rfl⟩,hr⟩ := h x
  rw [← hj.map_nhds_eq y,eventually_map] at hu
  obtain ⟨f,hf,ef⟩ := hr y (u ∘ j) C (by
    filter_upwards [hu] with z hz hzR
    obtain ⟨bd,v,hv,ev⟩ := hz hzR
    exact ⟨bd,v,hv,ev.comp_tendsto hj.continuous.continuousAt⟩)
  refine ⟨f,hf,?_⟩
  rw [← hj.map_nhds_eq y,eventually_map]
  exact ef

/-- Local projections suffice even if *no single* finite projection has all
components dominant. No dimension, connectedness or global integrality input. -/
theorem scalar_of_singular_completions (t : X ⟶ Caff m) [IsClosedImmersion t]
    (ht : t ≫ (Caff m ↘ Sp ℂ) = π)
    (hn : ∀ x ∉ locus π.smoothLocus.ι π s₀, let A := localCompletion (X.Os x.val.support)
                                            IsDomain A ∧ IsIntegrallyClosed A) :
    ScalarRemovable ((E₀ m) ∘ t.an ht) (locus π.smoothLocus.ι π s₀) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have hd := stalk_domains hn
  apply scalar_of_open_cover
  intro x
  have hc := Scheme.isClopen_component hd (irreducibleComponent_mem_irreducibleComponents x.val.support)
  let U : X.Opens := ⟨irreducibleComponent x.val.support,hc.isOpen⟩
  have : IsClosedImmersion U.ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [U.range_ι]
    exact hc.isClosed
  have : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp
    (isIrreducible_irreducibleComponent (x := x.val.support))
  have : AlgebraicGeometry.IsIntegral U.toScheme := by
    apply Scheme.isIntegral_of_domain
    intro z
    have := hd (U.ι z)
    exact (RingEquiv.ofBijective _ (U.ι.bijective_mapOs_flat z)).symm.injective.isDomain _
  let j := U.ι.an (s := s₀) (π' := π) rfl
  have hr : x ∈ range j := by
    rw [show range j = _ from U.ι.range_an_support (s := s₀) (π' := π) rfl,U.range_ι]
    exact mem_irreducibleComponent
  refine ⟨_,_,j,U.ι.isOpenEmbedding_an rfl,hr,?_⟩
  have ht' : (U.ι ≫ t) ≫ (Caff m ↘ Sp ℂ) = U.ι ≫ π := by rw [Category.assoc,ht]
  have coords : ((E₀ m) ∘ t.an ht) ∘ j = (E₀ m) ∘ (U.ι ≫ t).an ht' := by
    funext y
    exact congrArg (E₀ m) (Subtype.ext (Scheme.pt.pt_comp U.ι t y.val).symm)
  have reg : j ⁻¹' locus π.smoothLocus.ι π s₀ =
      locus (U.ι ≫ π).smoothLocus.ι (U.ι ≫ π) s₀ := by
    unfold Q478.Res.Glue.locus
    rw [π.smoothLocus.range_ι,(U.ι ≫ π).smoothLocus.range_ι,← Scheme.Hom.preimage_smoothLocus_eq]
    rfl
  rw [coords,reg]
  refine scalarRemovable_of_algebraicCompletion _ ht' _ ?_ (fun y _ ↦ of_integral _ ht' y)
  intro y hy
  rw [← reg] at hy
  exact restrict_completion U.ι y.val.support (hn (j y) hy)

end Components
end LocalSheets

/-- On an integral affine complex atlas the old projection hypothesis is a theorem. -/
theorem pointwiseProjections_of_integral {R : Atlas (Sp ℂ)} (I : ComplexAtlas R)
    [IsAffine R.U] [AlgebraicGeometry.IsIntegral I.obj.X] : PointwiseProjections I := by
  have : IsSFT I.obj.π := I.objFT
  have : LocallyOfFinitePresentation I.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨m,t,ht,h⟩ := Isolated.affine_coordinates I
  exact fun x _ ↦ ⟨m,t,ht,h,LocalSheets.of_integral t ht x⟩

section Applications
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {R : Atlas (Sp ℂ)} {Z : Scheme.{0}}

/-- The affine atlas version for the *given* resolution open. Different clopen
components may have different dimensions; the ambient coordinates are common. -/
theorem removal_of_singular_completions (I : ComplexAtlas R) [IsAffine R.U]
    {j : Z ⟶ I.obj.X} [IsOpenImmersion j] (hj : Smooth (j ≫ I.obj.π)) (hd : DenseRange j)
    (hn : ∀ x ∉ Isolated.regular I, let A := localCompletion (I.obj.X.Os x.val.support)
                                   IsDomain A ∧ IsIntegrallyClosed A) :
    ∃ (m : ℕ) (e : I.obj.ratPt → Cn m),
      Ambient e (locus j I.obj.π s₀) ∧ ScalarRemovable e (locus j I.obj.π s₀) := by
  have : IsSFT I.obj.π := I.objFT
  have : LocallyOfFinitePresentation I.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨m,t,ht,_⟩ := Isolated.affine_coordinates I
  have sm : Smooth (I.obj.π.smoothLocus.ι ≫ I.obj.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  exact ⟨m,_,removable_of_smoothLocus hj hd (affine_ambient sm t ht)
    (LocalSheets.scalar_of_singular_completions t ht hn)⟩

open Positive.ResolutionArrows
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Twelve.PeriodFrames Q478.Hodge Positive.TransportAdapter PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.inc
  WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}

/-- `representatives_of_exceptional_covers` without the external projections. -/
theorem representatives_of_singular_completions [IsAffine R.U] (h : Original J period)
    (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (fib : ∀ x ∉ locus i J.reduced.obj.π s₀, CellCover (pullback.snd p x.val.hom) ∨
      DoubleParametrization (pullback.snd p x.val.hom))
    (hn : ∀ x ∉ Isolated.regular J.reduced, let A := localCompletion (J.reduced.obj.X.Os x.val.support)
                                           IsDomain A ∧ IsIntegrallyClosed A) :
    ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have hi : Smooth (i ≫ J.reduced.obj.π) := by rw [← P.over]; infer_instance
  obtain ⟨_,_,he,hr⟩ := removal_of_singular_completions J.reduced hi hd hn
  exact representatives h (klt_descent hp hd (comparison_of_exceptional_covers hp hd fib)
    h.reduction.finite hl) (tests_of_removable he (analytic_resolution hp s₀ hd).2.1 hr)

/-- The §6 arithmetic endpoint needs no projection test even on disconnected
atlases. Fibre topology, completed normality and frame positivity remain inputs. -/
theorem normalStep_of_singular_completions {S : Scheme.{0}} [S.IsSeparated] {D : Atlas S}
    [IsAffine D.U] [GroupoidLaws D] {σ : Sp ℂ ⟶ S} (A : RelativeScalarAtlas D σ J)
    (h : Original J period) (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (fib : ∀ x ∉ locus i J.reduced.obj.π s₀, CellCover (pullback.snd p x.val.hom) ∨
      DoubleParametrization (pullback.snd p x.val.hom))
    (hn : ∀ x ∉ Isolated.regular J.reduced, let B := localCompletion (J.reduced.obj.X.Os x.val.support)
                                           IsDomain B ∧ IsIntegrallyClosed B)
    (big : letI := affine_relative A
           let a := (representatives_of_singular_completions h hd hp hl fib hn).choose_spec
           ∀ I : ImmersedPatch J, ∃ W : WindowCompletion I.patch.O,
             Big (logCanonical W.T.π ((a.windowFrame I).maxBoundary W.tori))) :
    PlaceFiber.NormalStepAt D σ := by
  let := affine_relative A
  have a := (representatives_of_singular_completions h hd hp hl fib hn).choose_spec
  exact normalStep_of_finite_relative A (a.finite_of_big big)

end Applications
end Positive.TheoremSix

#print axioms Positive.TheoremSix.LocalSheets.of_closed
#print axioms Positive.TheoremSix.LocalSheets.of_dominant_components
#print axioms Positive.TheoremSix.LocalSheets.of_integral
#print axioms Positive.TheoremSix.pointwiseProjections_of_integral
#print axioms Positive.TheoremSix.LocalSheets.stalk_domains
#print axioms Positive.TheoremSix.LocalSheets.scalar_of_singular_completions
#print axioms Positive.TheoremSix.removal_of_singular_completions
#print axioms Positive.TheoremSix.representatives_of_singular_completions
#print axioms Positive.TheoremSix.normalStep_of_singular_completions
