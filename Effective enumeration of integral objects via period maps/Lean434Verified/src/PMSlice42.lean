import GenusSliceBridge40

/-! # A Cartier quotient as the closed direct image of the restricted twist

The section cuts out the actual scheme-theoretic hypersurface.  First compute
its holomorphic ideal and the kernel of the adjoint restriction.  The final
base-change arrow is constructed from a model on the hypersurface alone.

The second half constructs the smooth hypersurface through each marked
point, including the dimension drop, and iterates the argument. For a
smooth projective scheme of pure dimension the existence of a model is
then equivalent to H¹ finiteness on the bundle and on its
smooth closed restrictions of strictly intermediate dimension. No analytic
finiteness theorem for arbitrary bundles is asserted.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Proper
open CategoryTheory.Limits
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.AlgebraicBlocks.CartierSlice

/-- In local coordinates, base change along a principal quotient kills
precisely the multiples of the given equation. -/
theorem principal_kernel {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    [Module.Free R M] [Module.Finite R M] {σ : R →+* S} {f : M →ₛₗ[σ] N}
    {t : R} (hk : RingHom.ker σ = Ideal.span {t}) (hf : IsBC σ f) (x : M) :
    f x = 0 ↔ ∃ y, t • y = x := by
  classical
  constructor
  · intro hx
    let b := Module.Free.chooseBasis R M
    have h (i) : t ∣ b.repr x i := by
      rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
      let a : M →ₛₗ[σ] S := σ.toSemilinearMap.comp (b.coord i)
      change a x = 0
      rw [← hf.lift_apply a, hx, map_zero]
    choose c hc using h
    refine ⟨∑ i, c i • b i, ?_⟩
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← hc i]).trans (b.sum_repr x)
  · rintro ⟨y,rfl⟩
    have ht : σ t = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (Set.mem_singleton t))
    rw [map_smulₛₗ, ht, zero_smul]

section DirectImage
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {R : RingSh.{0} (TopSite X)} {S : RingSh.{0} (TopSite Z)}
    {i : C(Z, X)} {β : RingSh.Map (TopSite.map i) R S}
    {F : ModSh.{0,0,0} R} {G : ModSh.{0,0,0} S} {L : LineBundle R} {s : R.Raw}

/-- This equality is in the ambient sheaf, not just on fibres of the slice. -/
theorem restriction_exact (hi : IsClosedEmbedding i) (hs : L.Reg s)
    (hin : ∀ z, Surjective (β z) ∧ RingHom.ker (β z) = Ideal.span {s (i z)})
    (hout : ∀ x ∉ Set.range i, IsUnit (s x)) (hF : F.VB)
    {v : ModSh.Map β (F.twist L) G} (hv : v.IsBC) :
    v.transpose.ker = (F.smulMap s hs).range ∧ ∀ x, Surjective (v.transpose x) := by
  obtain ⟨hbij, hoff⟩ := (ModSh.Map.isPush_iff_isClosedEmbedding hi).mp (β.isPush_counitMod G)
  constructor
  · apply ModSh.Sub.ext
    funext x
    ext w
    change v.transpose x w = 0 ↔ ∃ y : F x, s x • y = w
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      let _ := ((hF.twist L) (i z)).free
      let _ := ((hF.twist L).ft (i z)).finite
      rw [← (hbij z).1.eq_iff, map_zero, v.counitMod_transpose]
      exact principal_kernel (hin z).2 (hv z) w
    · have := hoff x hx
      exact iff_of_true (Subsingleton.elim _ _) (((hout x hx).smul_bijective (β := F x)).2 w)
  · intro x w
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      obtain ⟨u,hu⟩ := (hv z).surjective (hin z).1 ((β.counitMod G) z w)
      exact ⟨u,(hbij z).1 ((v.counitMod_transpose z u).trans hu)⟩
    · have := hoff x hx
      exact ⟨0,Subsingleton.elim _ _⟩

/-- The canonical factorization of restriction through the Cartier quotient
exhibits that quotient as the direct image, with its defining equation. -/
theorem quotient_isPush (hi : IsClosedEmbedding i) (hs : L.Reg s)
    (hin : ∀ z, Surjective (β z) ∧ RingHom.ker (β z) = Ideal.span {s (i z)})
    (hout : ∀ x ∉ Set.range i, IsUnit (s x)) (hF : F.VB)
    {v : ModSh.Map β (F.twist L) G} (hv : v.IsBC) :
    ∃ d : ModSh.Map β (F.smulMap s hs).range.quotient G,
      d.IsPush ∧ ∀ z w, d z ((F.smulMap s hs).range.mkQ (i z) w) = v z w := by
  obtain ⟨hk,he⟩ := restriction_exact hi hs hin hout hF hv
  let K := (F.smulMap s hs).range
  let a := K.liftQ v.transpose hk.ge
  refine ⟨(β.counitMod G).precomp a, (β.isPush_counitMod G).precomp_iff a |>.mpr ?_,
    fun z w => v.counitMod_transpose z w⟩
  intro x
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨w,rfl⟩ := K.mkQ_surjective x y
    change v.transpose x w = 0 at hy
    have hw : w ∈ v.transpose.ker x := hy
    rw [hk] at hw
    exact (Submodule.Quotient.mk_eq_zero (K x)).mpr hw
  · intro y
    obtain ⟨w,rfl⟩ := he x y
    exact ⟨K.mkQ x w,rfl⟩
end DirectImage

section Immersion
variable {Y Z : SchFT ℂ} (i : Z ⟶ Y)

/-- Analytic restriction along the given algebraic inclusion. -/
abbrev holRestrict := HolSheaf.map (⟨i.pt, i.continuous_pt cxPt⟩ : C(Z.ratPt, Y.ratPt))
  (fun x => i.regAt_pt x)
local notation "φ" => Y.π.anHolMap cxPt
local notation "ψ" => Z.π.anHolMap cxPt
local notation "β" => holRestrict i

private theorem hol_natural (q : Z.ratPt) (a : Y.π.AOs (i.pt q)) :
    Z.π.anHolOs q (i.hom.anMapOs i.over q a) = (β) q (Y.π.anHolOs (i.pt q) a) := by
  have e := i.hom.anHolOs_naturality (𝟙 _) (π := Z.π) (ρ := Y.π)
    (by rw [i.over,Category.comp_id]) (Scheme.pt.pt_id cxPt) q
  exact DFunLike.congr_fun e a

private theorem transport_kernel {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (j : A →+* B) (g : C →+* D)
    (u : A →+* C) (v : B →+* D) (hj : Surjective j) (hu : Bijective u)
    (hv : Bijective v) (e : ∀ a, v (j a) = g (u a)) :
    Surjective g ∧ RingHom.ker g = (RingHom.ker j).map u := by
  constructor
  · intro d
    obtain ⟨b,rfl⟩ := hv.2 d
    obtain ⟨a,rfl⟩ := hj b
    exact ⟨_, (e a).symm⟩
  have eq : Ideal.comap u (RingHom.ker g) = RingHom.ker j := by
    ext a
    change g (u a) = 0 ↔ j a = 0
    rw [← e]
    exact map_eq_zero_iff _ hv.1
  rw [← eq, Ideal.map_comap_of_surjective u hu.2]

variable [Smooth Y.π] [Smooth Z.π] [IsClosedImmersion i.hom]

/-- The actual holomorphic restriction is a quotient by the extended
algebraic ideal; smoothness identifies analytic local rings with holomorphic germs. -/
theorem hol_kernel (q : Z.ratPt) :
    Surjective ((β) q) ∧ RingHom.ker ((β) q) =
      (i.hom.ker.stalk (i.pt q).val.support).map ((φ) (i.pt q)) := by
  have hs : Surjective (i.hom.mapOs q.val.support) :=
    SurjectiveOnStalks.stalkMap_surjective _ _
  obtain ⟨surj,h⟩ := transport_kernel (i.hom.anMapOs i.over q).toRingHom ((β) q)
    (Y.π.anHolOs (i.pt q)).toRingHom (Z.π.anHolOs q).toRingHom
    (i.hom.anMapOs_surjective i.over q hs) (Y.π.bijective_anHolOs _)
    (Z.π.bijective_anHolOs _) (hol_natural i q)
  rw [i.hom.anMapOs_ker i.over q hs, ← i.hom.stalk_ker] at h
  exact ⟨surj,h.trans (Ideal.map_map ..)⟩

/-- The cartesian comparison square used to descend a model, including
its stalk pushouts. -/
theorem hol_closedSquare : QC.ClosedSquare (φ) i.hom.map𝒪 (β) (ψ) := by
  refine ⟨i.hom.isClosedEmbedding, i.isClosedEmbedding_pt cxPt,
    fun x hx => (i.mem_range_analytic_pt x).mpr hx, fun _ => rfl, ?_⟩
  intro q
  have hs : Surjective (i.hom.mapOs q.val.support) :=
    SurjectiveOnStalks.stalkMap_surjective _ _
  have hk := (hol_kernel i q).2
  change RingHom.ker ((β) q) = (i.hom.ker.stalk (i.hom q.val.support)).map _ at hk
  rw [i.hom.stalk_ker] at hk
  exact (CommRingCat.isPushout_of_surjective_of_ker (i.hom.mapOs q.val.support)
    ((φ) (i.pt q)) ((ψ) q) ((β) q)
    (fun r => (congrArg (Z.π.anHolOs q) (i.hom.anMapOs_anOs i.over q r).symm).trans
      (hol_natural i q _)) hs (hol_kernel i q).1 hk.le).flip

/-- Strict naturality of the hyperplane twist in the raw framing. -/
theorem restrict_line (L : Y.X.Line) :
    (β).lineMap ((φ).lineMap L) = (ψ).lineMap (i.hom.lineMap L) := by
  apply LineBundle.ext_frame
  intro z
  obtain ⟨u, hu⟩ := L.exists_frame (i.pt z).val.support
  refine ⟨Units.map (β).rawMap.toMonoidHom (Units.map (φ).rawMap.toMonoidHom u),
    (β).regAt_lineMap ((φ).regAt_lineMap hu), ?_⟩
  change (_ : LineBundle _).RegAt z ((β).rawMap ((φ).rawMap u.val))
  rw [(hol_closedSquare i).raw]
  exact (ψ).regAt_lineMap (i.hom.map𝒪.regAt_lineMap hu)

variable {L : Y.X.Line} {s : Y.X.Raw} (hs : Cuts i.hom.ker L s)
  {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
local notation "Λ" => RingSh.Map.lineMap (φ) L
local notation "σ" => RingSh.Map.rawMap (φ) s
local notation "Q" => ModSh.Sub.quotient (ModSh.Hom.range (ModSh.smulMap F (σ) (RingSh.Map.reg_lineMap (φ) (Cuts.reg hs))))

include hs in
/-- The closed immersion, not an extra analytic hypothesis, gives the two
stalk conditions needed by the direct-image calculation. -/
theorem cut_stalks :
    (∀ z : Z.ratPt, Surjective ((β) z) ∧ RingHom.ker ((β) z) = Ideal.span {(σ) (i.pt z)}) ∧
    ∀ x : Y.ratPt, x ∉ Set.range (i.pt : Z.ratPt → Y.ratPt) → IsUnit ((σ) x) := by
  constructor
  · intro z
    refine ⟨(hol_kernel i z).1, ?_⟩
    rw [(hol_kernel i z).2, hs.stalk, Ideal.map_span, Set.image_singleton]
    rfl
  · intro x hx
    have hn : x.val.support ∉ Set.range i.hom := mt (i.mem_range_analytic_pt x).mpr hx
    have hu : IsUnit (s x.val.support) := hs.isUnit_iff.mpr (by
      rw [← SetLike.mem_coe, Scheme.Hom.support_ker, i.hom.isClosedEmbedding.isClosed_range.closure_eq]
      exact hn)
    exact hu.map ((φ) x)

/-- The Cartier quotient is the closed direct image of the *restricted*
bundle, twisted on the slice. The second clause identifies the composite
with the actual base-change map on every stalk, including the twist. -/
theorem cartier_direct_image (hF : F.VB) :
    ∃ d : ModSh.Map (β) Q (((β).pullMod F).twist ((β).lineMap (Λ))),
      d.IsPush ∧ ∀ z w, d z ((F.smulMap (σ) ((φ).reg_lineMap hs.reg)).range.mkQ (i.pt z) w) =
        ((β).unitMod F).twist (Λ) z w := by
  obtain ⟨hin,hout⟩ := cut_stalks i hs
  exact quotient_isPush (i.isClosedEmbedding_pt cxPt) ((φ).reg_lineMap hs.reg) hin hout hF
    (((β).isBC_unitMod F).twist (Λ))

/-- The comparison square commutes on arbitrary raw sections, and the
vertical arrow on the analytic side really lifts the restriction map. -/
theorem cartier_square (hF : F.VB) {B : ModSh.{0,0,0} Z.X.𝒪}
    {w : ModSh.Map (ψ) B (((β).pullMod F).twist ((β).lineMap (Λ)))} (hw : w.IsBC) :
    ∃ (d : ModSh.Map (β) Q (((β).pullMod F).twist ((β).lineMap (Λ))))
      (u : ModSh.Map (φ) (i.hom.map𝒪.pushMod B) Q),
      d.IsPush ∧ u.IsBC ∧
      (∀ z t, d z ((F.smulMap (σ) ((φ).reg_lineMap hs.reg)).range.mkQ (i.pt z) t) =
        ((β).unitMod F).twist (Λ) z t) ∧
      ∀ a, d.rawMap (u.rawMap a) = w.rawMap ((i.hom.map𝒪.counitMod B).rawMap a) := by
  obtain ⟨d,hd,ed⟩ := cartier_direct_image i hs hF
  obtain ⟨u,hu,eu⟩ := (hol_closedSquare i).exists_bc (i.hom.map𝒪.isPush_counitMod B) hd hw
  exact ⟨d,u,hd,hu,ed,eu⟩

/-- Explicit algebraic model of the ambient quotient: push forward the
twist of a model of the **untwisted** restriction. No algebraization of F
or of the ambient twist is needed. -/
theorem cartier_model (hF : F.VB) {A : ModSh.{0,0,0} Z.X.𝒪} (hA : A.FP)
    {v : ModSh.Map (ψ) A ((β).pullMod F)} (hv : v.IsBC) :
    (i.hom.map𝒪.pushMod (A.twist (i.hom.lineMap L))).FP ∧
      ∃ u : ModSh.Map (φ) (i.hom.map𝒪.pushMod (A.twist (i.hom.lineMap L))) Q, u.IsBC := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have ht : ∃ w : ModSh.Map (ψ) (A.twist (i.hom.lineMap L))
      (((β).pullMod F).twist ((β).lineMap (Λ))), w.IsBC := by
    rw [restrict_line i L]
    exact ⟨_,hv.twist _⟩
  obtain ⟨w,hw⟩ := ht
  obtain ⟨_,u,_,hu,-⟩ := cartier_square i hs hF hw
  exact ⟨(hA.twist _).pushMod i.hom, u,hu⟩

include hs in
/-- The defining equation is regular at every analytic stalk and a nonunit
at the specified point. Only the algebraic Cartier condition is needed. -/
theorem equation_at (hc : i.hom.ker.IsCartier) {x : Y.ratPt}
    (hx : x ∈ Set.range (i.pt : Z.ratPt → Y.ratPt)) :
    (∀ y : Y.ratPt, (σ) y ≠ 0) ∧ (σ) x ∈ IsLocalRing.maximalIdeal ((HolSheaf Y.ratPt) x) := by
  constructor
  · intro y
    have hn : s y.val.support ≠ 0 := nonZeroDivisors.ne_zero (hs.regular hc y.val.support)
    exact (map_ne_zero_iff _ (ReflectSaturation.faithfullyFlat (Y := Y) y).injective).mpr hn
  · obtain ⟨z,rfl⟩ := hx
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    have hk := ((cut_stalks i hs).1 z).2
    exact RingHom.ker_ne_top ((β) z) (hk.trans (Ideal.span_singleton_eq_top.mpr hu))

/-- Move a slice to the framing of an actual projective embedding without
changing the closed subscheme or the bundle on it. -/
theorem reframe {X : Scheme.{0}} {I : X.IdealSheafData} {M N : X.Line} {t : X.Raw}
    (ht : Cuts I M t) (e : LineBundle.Isomorphic M N) : ∃ a : X.Raw, Cuts I N a := by
  obtain ⟨u,rfl⟩ := LineBundle.isomorphic_iff.mp e
  refine ⟨u.val * t, LineBundle.reg_principalLine_mul.mpr ht.reg, fun x => ?_⟩
  rw [ht.stalk]
  exact (Ideal.span_singleton_mul_left_unit (u.isUnit.map (Pi.evalRingHom _ x)) (t x)).symm
end Immersion

section Assembly
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
  {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- A model on each *untwisted* slice suffices for the existing Cartier
seed. Neither a model for the ambient bundle nor one for the quotient is
an input. -/
theorem seed_of_restricted_models (hF : F.VB) (hf : FinH1 (HolSheaf Y.ratPt).holScalar F)
    (h : ∀ x : Y.ratPt, ∃ (Z : SchFT ℂ) (_ : Smooth Z.π) (i : Z ⟶ Y)
      (_ : IsClosedImmersion i.hom) (L : Y.X.Line) (s : Y.X.Raw),
      L.IsVeryAmple Y.π ∧ Cuts i.hom.ker L s ∧ i.hom.ker.IsCartier ∧
      x ∈ Set.range (i.pt : Z.ratPt → Y.ratPt) ∧
      ∃ (A : ModSh.{0,0,0} Z.X.𝒪) (_ : A.FP)
        (v : ModSh.Map (Z.π.anHolMap cxPt) A ((holRestrict i).pullMod F)), v.IsBC) :
    Seed (Y := Y) F := by
  have := IsProjective.isProper Y.π
  refine ⟨hf,fun x => ?_⟩
  obtain ⟨Z,hZ,i,hi,L,s,hL,hs,hc,hx,A,hA,v,hv⟩ := h x
  obtain ⟨ι,hι,g,hg,he⟩ := hL.exists_closed
  obtain ⟨t,ht⟩ := reframe hs he.symm
  obtain ⟨hn,hm⟩ := equation_at i ht hc hx
  obtain ⟨ha,u,hu⟩ := cartier_model i ht hF hA hv
  exact ⟨ι,hι,g,hg,_,(Y.π.anHolMap cxPt).reg_lineMap ht.reg,hn,hm,_,ha,u,hu⟩
end Assembly

/-! ## A smooth cut through an arbitrary positive-dimensional point

We only need the one-point case: extend a local parameter by an ample
denominator, normalize its first jet, then use ordinary open Bertini with
the squared minors of a projective embedding. -/
section Pointed
open Scheme.Hom IsLocalRing
variable {X : Scheme.{0}} {f : X ⟶ Sp ℂ} {M : X.Line} {x : X.pt ℂ}

/-- The two-coordinate minors at the marked point vanish there and have
no common zero elsewhere. Squaring them fixes the first-order jet. -/
private theorem perturbations (hM : M.IsVeryAmple f) (hx : f.pt x = Sp.pt (.id ℂ))
    {n : ℕ} (hn : 2 < n) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → X.Raw),
      (∀ i, LineBundle.Reg (M ^ n) (a i)) ∧
      (∀ i, a i x.support ∈ maximalIdeal _ ^ 2) ∧
      ∀ z : X, z ≠ x.support → f.JetSeparatesAt z a := by
  classical
  obtain ⟨κ,hκ,s,hs,hg⟩ := LineBundle.isVeryAmple_iff.mp hM
  let _ := Fintype.ofFinite κ
  let w (ij : κ × κ) := f.spCoord (x.eval (s ij.2)) * s ij.1 -
    f.spCoord (x.eval (s ij.1)) * s ij.2
  have hw (ij) : LineBundle.Reg M (w ij) := by
    apply LineBundle.Reg.sub
    · exact fun z => (hs.reg _ z).left_mul' (f.regAt_spCoord _ z)
    · exact fun z => (hs.reg _ z).left_mul' (f.regAt_spCoord _ z)
  have hzero (ij) : w ij x.support ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff x.evalOs, ← x.eval_def]
    simp [w, hx, mul_comm]
  have hunit (z : X) (hz : z ≠ x.support) : ∃ ij, IsUnit (w ij z) := by
    obtain ⟨A, _, y, rfl⟩ : ∃ (A : Type) (_ : Field A) (y : X.pt A), y.support = z :=
      ⟨_, _, (X.ptOs z).map (IsLocalRing.residue _), by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]⟩
    by_contra! hn'
    let a := (f.pt y).toRingHom
    have ef : f.pt y = f.pt (x.map a) := by
      rw [Scheme.pt.pt_map, hx, Sp.pt_map, RingHom.comp_id, Sp.pt_toRingHom]
    have eg : hs.hom.pt y = hs.hom.pt (x.map a) := by
      rw [Scheme.pt.pt_map]
      refine ((hs.hasCoords.rep y).eq_iff_cross ((hs.hasCoords.rep x).map a)).mpr fun i j => ?_
      specialize hn' (i,j)
      rw [← isUnit_map_iff y.evalOs, ← y.eval_def, isUnit_iff_ne_zero, not_ne_iff] at hn'
      simpa [w, sub_eq_zero, a, mul_comm] using hn'
    have e : y = x.map a := by
      apply Scheme.pt.ext
      rw [← cancel_mono (prod.lift f hs.hom), prod.comp_lift, prod.comp_lift]
      exact congrArg₂ prod.lift (congrArg Scheme.pt.hom ef) (congrArg Scheme.pt.hom eg)
    exact hz ((congrArg Scheme.pt.support e).trans (x.support_map a))
  let r := n - 2
  let τ := (Fin r → κ) × (κ × κ)
  refine ⟨τ,inferInstance,fun j => (∏ a, s (j.1 a)) * w j.2 ^ 2,fun j => ?_,fun j => ?_,fun z hz => ?_⟩
  · have hp := LineBundle.reg_prod (I := Finset.univ) (N := fun _ : Fin r => M)
      (f := fun a => s (j.1 a)) (fun _ _ => hs.reg _)
    simpa [← pow_add, r, Nat.sub_add_cancel hn.le] using hp.mul ((hw j.2).pow 2)
  · exact Ideal.mul_mem_left _ ((∏ a, s (j.1 a)) x.support) (Ideal.pow_mem_pow (hzero j.2) 2)
  · obtain ⟨ij,hij⟩ := hunit z hz
    refine ((hs.hasCoords.jetSeparatesAt f z).pow (show 0 < r from Nat.sub_pos_of_lt hn)).mul
      (t := fun j => w j ^ 2) ⟨ij,?_⟩
    exact hij.pow 2

private theorem extend_jet [IsProjective f] (hx : f.pt x = Sp.pt (.id ℂ))
    (u : X.Os x.support) (hu : x.evalOs u = 0) :
    ∃ (L : X.Line) (_ : L.IsVeryAmple f) (n : ℕ) (_ : 2 < n) (b : X.Raw),
      LineBundle.Reg (L ^ n) b ∧ u - b x.support ∈ maximalIdeal _ ^ 2 := by
  have := IsProjective.isProper f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple f
  obtain ⟨a,ha,ea⟩ := X.exists_regAt u
  obtain ⟨U,hxU,hU⟩ := ha.exists_regOn
  obtain ⟨k,hk,t,ht,hxt,_,htU⟩ := hH.isAmple.exists_unitOpen_le hxU
  obtain ⟨n,hn,b,hb,eb,_⟩ := ((eventually_gt_atTop 2).and
    (ht.eventually_extend_func (hU.mono htU))).exists
  let c := f.spCoord ((x.eval t ^ n)⁻¹)
  refine ⟨H ^ k, hH.pow hk, n, hn, c * b, fun z => (hb z).left_mul' (f.regAt_spCoord _ z), ?_⟩
  have ht' : x.eval t ≠ 0 := isUnit_iff_ne_zero.mp ((ht.mem_unitOpen.mp hxt).map x.evalOs)
  have e : x.evalOs (c x.support) * x.evalOs (t x.support) ^ n = 1 := by
    unfold c
    rw [← x.eval_def, ← x.eval_def, f.eval_spCoord, hx, Sp.toRingHom_pt]
    exact inv_mul_cancel₀ (pow_ne_zero n ht')
  have hd : 1 - c x.support * t x.support ^ n ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff x.evalOs, map_sub, map_one,
      map_mul, map_pow, e, sub_self]
    exact not_isUnit_zero
  have hu' : u ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff x.evalOs, hu]
    exact not_isUnit_zero
  rw [Pi.mul_apply,eb _ hxt,ea,← mul_assoc,← one_sub_mul,pow_two]
  exact Ideal.mul_mem_mul hd hu'

private theorem pointed_bertini [IsProjective f] [Smooth f] (hx : f.pt x = Sp.pt (.id ℂ))
    (hd : 0 < f.rdim x.support) :
    ∃ (L : X.Line) (I : X.IdealSheafData) (s : X.Raw),
      L.IsVeryAmple f ∧ Cuts I L s ∧ x.support ∈ I.support ∧
      f.SNC (Option.elim · I (fun _ : Empty => ⊤)) := by
  have := IsProjective.isProper f
  have h : f.SNC (fun _ : Empty => ⊤) := snc_empty.mpr inferInstance
  obtain ⟨u,hu,ht⟩ := (h.sncAt _).exists_sliceAt x (by rw [hx, Sp.toRingHom_pt]) (by
    have : IsEmpty (active x.support (fun _ : Empty => (⊤ : X.IdealSheafData))) :=
      ⟨fun j => j.val.elim⟩
    simpa using hd)
  obtain ⟨L,hL,n,hn,b,hb,eb⟩ := extend_jet hx u hu
  obtain ⟨ι,hι,a,ha,ha₀,hj⟩ := perturbations hL hx hn
  let v : Set X := {z | z ≠ x.support}
  have ho : IsOpen v := by
    suffices v = ↑(⨆ j, X.unitOpen (a j)) from this.symm ▸ TopologicalSpace.Opens.isOpen _
    ext z
    rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
    simp only [(ha _).mem_unitOpen]
    refine ⟨fun hz => (hj z hz).exists_isUnit, ?_⟩
    rintro ⟨i,hi⟩ (rfl : z = x.support)
    have hm : a i x.support ∈ maximalIdeal _ := Ideal.pow_le_self (by decide : 2 ≠ 0) (ha₀ i)
    exact hm hi
  obtain ⟨c,I,hI,hv⟩ := (bertiniOn ho (fun z _ => h.sncAt z) hb ha hj).exists
  let s := b + ∑ i, f.spCoord (c i) * a i
  have hs : LineBundle.Reg (L ^ n) s := hb.add (f.reg_sum_spCoord ha c)
  have he : u - s x.support ∈ maximalIdeal _ ^ 2 := by
    unfold s
    rw [Pi.add_apply, ← sub_sub, Finset.sum_apply]
    exact sub_mem eb (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ha₀ i))
  refine ⟨L ^ n,I,s,hL.pow (by omega),⟨hs,hI⟩,?_,snc_iff.mpr fun z => ?_⟩
  · have hm : u ∈ maximalIdeal _ := fun h' => (h'.map x.evalOs).ne_zero hu
    have hms : s x.support ∈ maximalIdeal _ := by
      rw [← sub_sub_cancel u (s x.support)]
      exact sub_mem hm (Ideal.pow_le_self (by decide : 2 ≠ 0) he)
    rw [I.mem_support_iff_stalk_ne_top,hI,Ne,Ideal.span_singleton_eq_top]
    exact hms
  · by_cases hz : z = x.support
    · subst z
      exact (h.sncAt _).option ((Scheme.IdealSheafData.fg_line hs hI).fgAt _) (hI _) (ht.congr he)
    · exact hv z hz
end Pointed

section Descent
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
    {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- A smooth scheme-theoretic hyperplane through the given point, allowing
re-embedding. Dimension drops by one along the whole slice, not only at x. -/
theorem pointed_slice (x : Y.ratPt) (hd : 0 < Y.π.rdim x.val.support) :
    ∃ (Z : SchFT ℂ) (_ : Smooth Z.π) (_ : IsProjective Z.π) (i : Z ⟶ Y)
      (_ : IsClosedImmersion i.hom) (L : Y.X.Line) (s : Y.X.Raw),
      L.IsVeryAmple Y.π ∧ Cuts i.hom.ker L s ∧ i.hom.ker.IsCartier ∧
      x ∈ Set.range (i.pt : Z.ratPt → Y.ratPt) ∧
      ∀ z : Z.X, Z.π.rdim z + 1 = Y.π.rdim (i.hom z) := by
  obtain ⟨L,I,s,hL,hs,hx,h⟩ := pointed_bertini (f := Y.π) (x := x.val) x.property hd
  let i := Y.closedImm I
  have hk : i.hom.ker = I := Y.ker_closedImm I
  have hm : Smooth (Y.closedSub I).π := by
    rw [← i.over]
    exact (h.stratum_one none hk).smooth
  have hp : IsProjective (Y.closedSub I).π := by
    rw [← i.over]
    have := IsProjective.of_isClosedImmersion i.hom
    exact IsProjective.comp _ _
  refine ⟨_,hm,hp,i,inferInstance,L,s,hL,by rwa [hk],by rw [hk]; exact h.isCartier none,?_,?_⟩
  · rw [i.mem_range_analytic_pt, ← Scheme.Hom.mem_support_ker, hk]
    exact hx
  · intro z
    have e := (h.sncAt (i.hom z)).rdim_stratum_range (e := fun _ : Unit => none)
      (fun _ _ _ => rfl) (by rw [iSup_const]; exact hk)
    rw [i.over, Nat.card_unique] at e
    exact e.symm

open OAI.NumberTheory.Vojta.Geometry.Numerical

/-- A single induction step, using only line generation of the restrictions
in the smaller dimension. The new hyperplane and the quotient model are
both constructed, rather than supplied to the induction. -/
theorem seed_of_lower_dim {d : ℕ} (hd : Pure Y.π (d + 1))
    (hF : F.VB) (hf : FinH1 (HolSheaf Y.ratPt).holScalar F)
    (ih : ∀ (Z : SchFT ℂ) [Smooth Z.π] [IsProjective Z.π] (i : Z ⟶ Y)
      [IsClosedImmersion i.hom], Pure Z.π d → ∀ z : Z.ratPt,
      FinitePresent.lineSpan ((holRestrict i).pullMod F) z = ⊤) : Seed (Y := Y) F := by
  apply seed_of_restricted_models hF hf
  intro x
  obtain ⟨Z,hm,hp,i,hi,L,s,hL,hs,hc,hx,he⟩ := pointed_slice x (by rw [hd _]; omega)
  have hZ : Pure Z.π d := fun z => Nat.add_right_cancel ((he z).trans (hd _))
  have hv := ((holRestrict i).isBC_unitMod F).vb hF
  obtain ⟨A,hA,⟨e⟩⟩ := (VBAlgebraize.model_iff (Y := Z) hv).mpr (ih Z i hZ)
  exact ⟨Z,hm,i,hi,L,s,hL,hs,hc,hx,A,hA,_,((Z.π.anHolMap cxPt).isBC_unitMod A).postcomp
    e.toHom (fun z => (e z).bijective)⟩
end Descent

/-! ## Dimension zero, iterated restrictions, and the H¹ criterion -/
open OAI.NumberTheory.Vojta.Geometry.Numerical FinitePresent
section ZeroDimension
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
    {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- On a zero-dimensional smooth projective scheme any stalk is interpolated
by a global section. -/
theorem span_zero_dim (h : Pure Y.π 0) (x : Y.ratPt) : lineSpan F x = ⊤ := by
  have : Nonempty Y.X := ⟨x.val.support⟩
  obtain ⟨_,_⟩ := discrete_of_dim Y.π (by rw [h.dim]; simp)
  have : DiscreteTopology Y.ratPt := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro p
    let σ : Y.ratPt → Y.X := Y.π.anSupport cxPt
    have he : σ ⁻¹' {σ p} = {p} := by
      ext y
      exact Y.support_injective.eq_iff
    rw [← he]
    exact (isOpen_discrete _).preimage (Y.π.anSupport cxPt).continuous
  apply lineSpan_of_generated (L := 1) _ x
  rw [F.twist_one]
  intro y _
  apply top_unique
  intro a _
  obtain ⟨t,_,et⟩ := F.exists_regAt a
  refine Submodule.subset_span ⟨t,?_,et⟩
  intro z _
  obtain ⟨s,hs,es⟩ := F.exists_regAt (t z)
  apply hs.congr
  rw [nhds_discrete, eventually_pure]
  exact es
end ZeroDimension

private theorem bc_change {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {R : RingSh.{0} (TopSite X)} {S : RingSh.{0} (TopSite Z)}
    {f g : Geom (TopSite Z) (TopSite X)} {φ : RingSh.Map f R S}
    {F : ModSh.{0,0,0} R} {G : ModSh.{0,0,0} S} (e : f = g) :
    (∃ u : ModSh.Map (φ.castBase e) F G, u.IsBC) ↔ (∃ u : ModSh.Map φ F G, u.IsBC) := by
  subst g
  rfl

private theorem comp_restriction {Y Z T : SchFT ℂ} (i : Z ⟶ Y) (j : T ⟶ Z)
    {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {G : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : ModSh.{0,0,0} (HolSheaf T.ratPt)}
    {u : ModSh.Map (holRestrict i) F G} {v : ModSh.Map (holRestrict j) G H}
    (hu : u.IsBC) (hv : v.IsBC) :
    ∃ w : ModSh.Map (holRestrict (j ≫ i)) F H, w.IsBC := by
  have h : ∃ w : ModSh.Map ((holRestrict j).comp (holRestrict i)) F H, w.IsBC :=
    ⟨_,hv.comp hu⟩
  unfold holRestrict at *
  rw [← HolSheaf.map_comp, bc_change] at h
  let a : C(T.ratPt, Z.ratPt) := ⟨j.pt,j.continuous_pt cxPt⟩
  let b : C(Z.ratPt, Y.ratPt) := ⟨i.pt,i.continuous_pt cxPt⟩
  let c : C(T.ratPt, Y.ratPt) := ⟨(j ≫ i).pt,(j ≫ i).continuous_pt cxPt⟩
  have e : c = b.comp a := by
    exact ContinuousMap.ext (fun t => SFT.pt_comp j i t)
  have aux : ∀ (d : C(T.ratPt,Y.ratPt)) (hd : ∀ t, HolAt d t), d = b.comp a →
      ∃ w : ModSh.Map (HolSheaf.map d hd) F H, w.IsBC := by
    rintro _ _ rfl
    exact h
  exact aux c _ e

section Restricted
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
    {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- Finiteness is required only for base changes of this particular bundle
to smooth closed subschemes of dimension strictly between zero and d. -/
def RestrictedH1 (Y : SchFT ℂ) (F : ModSh.{0,0,0} (HolSheaf Y.ratPt)) (d : ℕ) : Prop :=
  ∀ (Z : SchFT ℂ) [Smooth Z.π] [IsProjective Z.π] (i : Z ⟶ Y) [IsClosedImmersion i.hom]
    (m : ℕ), 0 < m → m < d → Pure Z.π m →
    ∀ (G : ModSh.{0,0,0} (HolSheaf Z.ratPt)) (v : ModSh.Map (holRestrict i) F G),
      v.IsBC → FinH1 (HolSheaf Z.ratPt).holScalar G

omit [IsProjective Y.π] [Smooth Y.π] in
private theorem restricted_step {d : ℕ} (hr : RestrictedH1 Y F (d+1))
    {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] (i : Z ⟶ Y) [IsClosedImmersion i.hom]
    (hz : Pure Z.π d) :
    (0 < d → FinH1 (HolSheaf Z.ratPt).holScalar ((holRestrict i).pullMod F)) ∧
      RestrictedH1 Z ((holRestrict i).pullMod F) d := by
  have hv := (holRestrict i).isBC_unitMod F
  refine ⟨fun hd' => hr Z i d hd' (Nat.lt_succ_self d) hz _ _ hv, ?_⟩
  intro T ht hq j hj m hm' hmd ht' H v h
  have : IsClosedImmersion (j ≫ i).hom := by rw [SFT.comp_hom]; infer_instance
  obtain ⟨w,hw⟩ := comp_restriction i j hv h
  exact hr T (j ≫ i) m hm' (Nat.lt_succ_of_lt hmd) ht' H w hw

/-- Dimension induction without a lower-dimensional algebraization premise.
The analytic input is first-cohomology finiteness on the original bundle
and its smooth positive-dimensional restrictions. -/
theorem span_of_restricted_H1 {d : ℕ} (hd : Pure Y.π d) (hF : F.VB)
    (hf : 0 < d → FinH1 (HolSheaf Y.ratPt).holScalar F) (hr : RestrictedH1 Y F d) :
    ∀ x : Y.ratPt, lineSpan F x = ⊤ := by
  induction d generalizing Y with
  | zero => exact span_zero_dim hd
  | succ d ih =>
    refine (seed_of_lower_dim hd hF (hf (Nat.succ_pos _)) ?_).span hF
    intro Z hm hp i hi hz
    obtain ⟨ha,hb⟩ := restricted_step hr i hz
    exact ih hz (((holRestrict i).isBC_unitMod F).vb hF) ha hb

/-- The actual Cartier seed, including FP quotient comparisons at all points,
from H¹ finiteness alone on the bundle and its indicated restrictions. -/
theorem seed_of_restricted_H1 {d : ℕ} (hd : Pure Y.π (d+1)) (hF : F.VB)
    (hf : FinH1 (HolSheaf Y.ratPt).holScalar F) (hr : RestrictedH1 Y F (d+1)) :
    Seed (Y := Y) F := by
  refine seed_of_lower_dim hd hF hf ?_
  intro Z hm hp i hi hz
  obtain ⟨ha,hb⟩ := restricted_step hr i hz
  exact span_of_restricted_H1 hz (((holRestrict i).isBC_unitMod F).vb hF) ha hb

/-- The one-dimensional step uses no lower-dimensional finiteness at all. -/
theorem curve_seed (hd : Pure Y.π 1) (hF : F.VB)
    (hf : FinH1 (HolSheaf Y.ratPt).holScalar F) : Seed (Y := Y) F := by
  exact seed_of_lower_dim (d := 0) hd hF hf (fun _ _ _ _ _ hz => span_zero_dim hz)
end Restricted

section Characterization
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
    {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

private theorem h1_of_model {A : ModSh.{0,0,0} Y.X.𝒪} (ha : A.FP)
    {u : ModSh.Map (Y.π.anHolMap cxPt) A F} (hu : u.IsBC) : FinH1 (HolSheaf Y.ratPt).holScalar F := by
  obtain ⟨ι,_,g,_⟩ := IsProjective.embedding (f := Y.π)
  simpa only [pow_zero, ModSh.twist_one] using (restrictions g ha hu).1 0

/-- Necessary as well as sufficient: the only analytic input left in this
induction is finiteness of H¹, not an unproved comparison morphism. -/
theorem model_iff_restricted_H1 {d : ℕ} (hd : Pure Y.π d) (hF : F.VB) :
    (∃ M : ModSh.{0,0,0} Y.X.𝒪, M.FP ∧ Nonempty (((Y.π.anHolMap cxPt).pullMod M).Equiv F)) ↔
      FinH1 (HolSheaf Y.ratPt).holScalar F ∧ RestrictedH1 Y F d := by
  constructor
  · rintro ⟨M,hM,⟨e⟩⟩
    let A := VBAlgebraize.ofEquiv (Y := Y) hM e hF
    refine ⟨h1_of_model A.vb.fp A.bc, ?_⟩
    intro Z hm hp i hi m _ _ _ G v hv
    have h := i.hom.map𝒪.isBC_unitMod A.alg
    have c := hol_closedSquare i
    have hw := (h.baseChangeMap_iff v (φ := Z.π.anHolMap cxPt) A.u c.geo
      (fun s => (c.raw s).symm)).mpr (hv.comp A.bc)
    exact h1_of_model (h.vb A.vb).fp hw
  · rintro ⟨hf,hr⟩
    exact (VBAlgebraize.model_iff hF).mpr (span_of_restricted_H1 hd hF (fun _ => hf) hr)

/-- In positive pure dimension the original seed is equivalent to the
same cohomological condition. -/
theorem seed_iff_restricted_H1 {d : ℕ} (hd : Pure Y.π (d+1)) (hF : F.VB) :
    Seed (Y := Y) F ↔ FinH1 (HolSheaf Y.ratPt).holScalar F ∧ RestrictedH1 Y F (d+1) := by
  refine ⟨fun h => ?_, fun h => seed_of_restricted_H1 hd hF h.1 h.2⟩
  exact (model_iff_restricted_H1 hd hF).mp ((VBAlgebraize.model_iff hF).mpr (h.span hF))
end Characterization

end Positive.Active.Deng.AlgebraicBlocks.CartierSlice
end
