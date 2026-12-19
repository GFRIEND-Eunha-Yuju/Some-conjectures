import TestEtale53Coincidence

/-! # Uniqueness of a covering lift along the two graph projections

Connected inverse images propagate the single algebraic coincidence to
an equality of lift germs. Only the bottom graph carries a covering lift.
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
section Topology
variable {A Z B E Y : Type} [TopologicalSpace A] [LocallyConnectedSpace A]
    [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace Y]

private theorem propagate (g : C(Z,A)) (b d : C(B,Z)) (D : C(A,A)) (e : C(Z,Y))
    (fac : ∀ x, g (d x) = D (g (b x))) (eq : ∀ x, e (b x) = e (d x))
    (pg : IsProperMap g) (pb : IsProperMap b)
    (cg : ∀ v, IsConnected (g ⁻¹' {v})) (cb : ∀ z, IsConnected (b ⁻¹' {z}))
    {q : E → Y} (hq : IsCoveringMap q) (s : Z → E) {W : Set A} (oW : IsOpen W)
    (cs : ContinuousOn s (g ⁻¹' W)) (es : ∀ z, g z ∈ W → q (s z) = e z)
    (t : A) (ht : t ∈ W) (fix : D t = t) (x : B) (hx : g (b x) = t) (coin : b x = d x) :
    ∀ᶠ v in 𝓝 t, ∀ y, g (b y) = v → s (b y) = s (d y) := by
  let U := W ∩ D ⁻¹' W
  let V := connectedComponentIn U t
  have hu : t ∈ U := ⟨ht,show D t ∈ W from fix.symm ▸ ht⟩
  have hv : t ∈ V := mem_connectedComponentIn hu
  have ov : IsOpen V := (oW.inter (oW.preimage D.continuous)).connectedComponentIn
  have con : IsConnected V := isConnected_connectedComponentIn_iff.mpr hu
  let T := b ⁻¹' (g ⁻¹' V)
  have ct : IsConnected T := connected_resolution_preimage b _ pb.isClosedMap
    (connected_resolution_preimage g _ pg.isClosedMap con (fun v _ ↦ cg v)) (fun z _ ↦ cb z)
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp ct
  have sub (z : T) : g (b z.val) ∈ U := connectedComponentIn_subset U t z.property
  have sub' (z : T) : g (d z.val) ∈ W := by rw [fac]; exact (sub z).2
  have xT : x ∈ T := show g (b x) ∈ V from hx.symm ▸ hv
  have he : (fun z : T ↦ s (b z.val)) = (fun z : T ↦ s (d z.val)) := by
    apply hq.eq_of_comp_eq (cs.comp_continuous (b.continuous.comp continuous_subtype_val)
      (fun z ↦ (sub z).1)) (cs.comp_continuous (d.continuous.comp continuous_subtype_val) sub') _ ⟨x,xT⟩
    · exact congrArg s coin
    · exact funext fun z ↦ (es _ (sub z).1).trans ((eq z.val).trans (es _ (sub' z)).symm)
  filter_upwards [ov.mem_nhds hv] with v hv' y hy
  exact congrFun he ⟨y,show g (b y) ∈ V from hy.symm ▸ hv'⟩
end Topology

open private graph from TestKlt50Change
variable {X A I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}
    {r : A ⟶ X} [Smooth (r ≫ π)] {w : pullback i r ⟶ Sp ℂ} {Z : Resolution.Model w}
    {g : Z.Y ⟶ A} {e : Z.Y ⟶ P.Y}

/-- For every primary element of the stabilizer, the chosen values of an
arbitrary covering lift coincide on nearby pairs over the original good open. -/
theorem primary_invariance (hp : P.Resolves i π p) (hd : DenseRange i)
    (hg : Z.Resolves (pullback.snd i r) (r ≫ π) g) (dg : DenseRange (pullback.snd i r))
    (sq : e ≫ p = g ≫ r) (we : e ≫ P.π = Z.π)
    (t : (r ≫ π).An s₀) (meets : ∃ y : A, y ⤳ t.val.support ∧ r y ∈ range i)
    (D : End A) (base : D ≫ r = r) (fix : D.pt t.val = t.val)
    {l k : ℕ} (hl : l.Prime) (period : D ^ (l ^ k) = 1)
    {E : Type} [TopologicalSpace E] {q : E → P.π.An s₀} (hq : IsCoveringMap q)
    (s : Z.π.An s₀ → E) {W : Set ((r ≫ π).An s₀)} (oW : IsOpen W) (ht : t ∈ W)
    (cs : ContinuousOn s (g.an hg.over ⁻¹' W)) (es : ∀ z, g.an hg.over z ∈ W → q (s z) = e.an we z)
    (u : (r ≫ π).An s₀ → Z.π.An s₀) (gu : ∀ a, g.an hg.over (u a) = a) :
    ∀ᶠ a in 𝓝 t, r.an (π' := π) rfl a ∈ locus i π s₀ →
      s (u a) = s (u (D.an (π' := r ≫ π) (by rw [← Category.assoc,base]) a)) := by
  have wD : D ≫ r ≫ π = r ≫ π := by rw [← Category.assoc,base]
  obtain ⟨B,b,d,hb,sd⟩ := graph hg (g ≫ D) Z.π
  have wd : d ≫ Z.π = B.π := by
    calc
      _ = d ≫ g ≫ r ≫ π := congrArg (d ≫ ·) hg.over.symm
      _ = B.π := by rw [← Category.assoc,sd,Category.assoc,Category.assoc,wD,hg.over,hb.over]
  have ran : range (pullback.snd (pullback.snd i r) (g ≫ D)) = range Z.j := by
    rw [IsOpenImmersion.range_pullbackSnd,← hg.preimage]
    change (g ≫ D) ⁻¹' range (pullback.snd i r) = g ⁻¹' range (pullback.snd i r)
    rw [IsOpenImmersion.range_pullbackSnd]
    ext a
    change r ((g ≫ D) a) ∈ range i ↔ r (g a) ∈ range i
    rw [← Scheme.Hom.comp_apply,Category.assoc,base]; rfl
  have db : DenseRange (pullback.snd (pullback.snd i r) (g ≫ D)) := by rw [DenseRange,ran]; exact Z.dense
  have := IsQuasiProjective.isSeparated P.π
  have := smooth_lpc (r ≫ π) s₀
  let G : C(Z.π.An s₀,(r ≫ π).An s₀) := ⟨g.an hg.over,g.continuous_an hg.over⟩
  let F : C((r ≫ π).An s₀,(r ≫ π).An s₀) := ⟨D.an wD,D.continuous_an wD⟩
  let M : C(Z.π.An s₀,P.π.An s₀) := ⟨e.an we,e.continuous_an we⟩
  let L : C(B.π.An s₀,Z.π.An s₀) := ⟨b.an hb.over,b.continuous_an hb.over⟩
  let H : C(B.π.An s₀,Z.π.An s₀) := ⟨d.an wd,d.continuous_an wd⟩
  obtain ⟨_,_,pg,_,ig,_⟩ := analytic_resolution hg s₀ dg
  obtain ⟨_,_,pb,sb,_,den⟩ := analytic_resolution hb s₀ db
  have fac (x) : G (H x) = F (G (L x)) := by
    apply Subtype.ext
    change g.pt (d.pt x.val) = D.pt (g.pt (b.pt x.val))
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp b g,← Scheme.pt.pt_comp,sd,Category.assoc]
  have eq (x) : M (L x) = M (H x) := by
    refine closure_minimal ?_ (isClosed_eq (M.continuous.comp L.continuous)
      (M.continuous.comp H.continuous)) (den x)
    intro y hy
    have hy' : (L y).val.support ∈ range Z.j := by rw [← ran]; exact hy
    rw [← hg.preimage,IsOpenImmersion.range_pullbackSnd] at hy'
    have h1 : p.an hp.over (M (L y)) ∈ locus i π s₀ := by
      change p (e (b y.val.support)) ∈ range i
      rw [← Scheme.Hom.comp_apply,sq]; exact hy'
    have h2 : p.an hp.over (M (L y)) = p.an hp.over (M (H y)) := by
      apply Subtype.ext
      change p.pt (e.pt (b.pt y.val)) = p.pt (e.pt (d.pt y.val))
      simp only [← Scheme.pt.pt_comp,sq,← Category.assoc d g,sd,Category.assoc,base]
    exact (analytic_resolution hp s₀ hd).2.2.2.2.1 h1 (show p.an hp.over (M (H y)) ∈ locus i π s₀ from h2 ▸ h1) h2
  have cg (a) : _root_.IsConnected (G ⁻¹' {a}) := (smooth_fibre hg dg a (by
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (inferInstance : Smooth (r ≫ π))]; trivial)).1
  have cb (z) : _root_.IsConnected (L ⁻¹' {z}) := (smooth_fibre hb db z (by
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (inferInstance : Smooth Z.π)]; trivial)).1
  obtain ⟨x,hx,cx⟩ := coincidence hg D t base fix hl period meets hb d sd
  have near := propagate G L H F M fac eq pg pb cg cb hq s oW cs es t ht (Subtype.ext fix) x
    (Subtype.ext (by rw [Scheme.pt.pt_comp] at hx; exact hx)) (Subtype.ext cx)
  filter_upwards [near] with a ha good
  obtain ⟨y,hy⟩ := sb (u a)
  have gy : G (L y) = a := (congrArg G hy).trans (gu a)
  have gy' : G (H y) = F a := (fac y).trans (congrArg F gy)
  have mem : F a ∈ locus (pullback.snd i r) (r ≫ π) s₀ := by
    change (F a).val.support ∈ range (pullback.snd i r)
    rw [IsOpenImmersion.range_pullbackSnd]
    change r ((F a).val.support) ∈ range i
    change (D ≫ r) a.val.support ∈ range i
    rw [base]; exact good
  have eq' : H y = u (F a) := ig (show G (H y) ∈ _ from gy'.symm ▸ mem)
    (show G (u (F a)) ∈ _ from (gu (F a)).symm ▸ mem) (gy'.trans (gu _).symm)
  exact (congrArg s hy.symm).trans ((ha y gy).trans (congrArg s eq'))

#print axioms primary_invariance
end Positive.TheoremSix.Etale53
