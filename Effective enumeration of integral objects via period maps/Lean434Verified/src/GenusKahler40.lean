import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalHodge
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormResolution

/-! The two Hodge-theoretic facts needed for genus zero.  We use the harmonic
projection and the filtration-preserving homotopy on *smooth* forms; no
purity or degeneration assumption is imposed on the holomorphic complex. -/
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Function Form Kahler

namespace GenusKahler40
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [CompactSpace X] [T2Space X] (τ : KForm X)
include τ

/-- A smooth filtered cycle bounding in all forms already bounds in the filtration. -/
private theorem strict_smooth (p i : ℤ) : Injective ((cxFil X p).ι.H i) := by
  rw [Cx.Hom.H_inj_iff]
  intro x hx hd
  let f := (cxFil X p).ι
  have ha := hasDeg_val (f.f i x)
  have hk := (τ.K_deg ha).val_term
  have hf : IsFil (val (f.f i x)) p := x.2
  have hm : term (i-1) (τ.K (val (f.f i x))) ∈ cxFil X p ⊤ (i-1) := by
    rw [mem_cxFil, hk]
    exact isFil_iff_hproj.mpr fun j hj => by
      rw [← τ.K_hproj, hf.hproj_eq_zero hj, map_zero]
  have hi : Injective (f.f i) := Subtype.val_injective
  refine ⟨⟨_,hm⟩, hi (val_injective ?_)⟩
  rw [← f.comm, val_d]
  change d (val (term (i-1) (τ.K (val (f.f i x))))) = val (f.f i x)
  rw [hk, τ.d_K_closed ((cycle_iff _).mp (hx.map f))]
  obtain ⟨a,ea⟩ := (bdry_iff' _).mp hd
  change d a = val (f.f i x) at ea
  rw [← ea, τ.P_d, sub_zero]

/-- Strictness for holomorphic hypercohomology, by the two comparison squares. -/
theorem strict_cut (p i : ℤ) : Injective (((holDiff X).cdga.cx.cut p).ι.rg.H i) := by
  have hs : Injective ((shFil X p).ι.rg.H i) := by
    intro x y h
    obtain ⟨a,rfl⟩ := (intoFil_qiso_of_paracompact X p i).2 x
    obtain ⟨b,rfl⟩ := (intoFil_qiso_of_paracompact X p i).2 y
    have e := Cx.Hom.congr_H (i := i) (into_fil X p)
    simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at e
    rw [e a, e b] at h
    exact congrArg _ (strict_smooth τ p i ((into_qiso_of_paracompact X i).1 h))
  intro x y h
  apply ((shOfHolFil_qiso X p).rg i).1
  apply hs
  have e := Cx.Hom.congr_H (i := i) (derivedOfHol_fil X p)
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at e
  rw [e x, e y, h]

/-- A harmonic one-form in F¹ vanishes if filtered H¹ vanishes. -/
private theorem harmonic_fil_zero (hs : Subsingleton ((cxFil X 1).cx.H 1))
    {α : Form X} (hd : α.HasDeg 1) (hf : α.IsFil 1) (ha : α ∈ τ.harmonic) : α = 0 := by
  let a : (cxFil X 1).cx.E 1 := ⟨term 1 α, by rw [mem_cxFil,hd.val_term]; exact hf⟩
  have hc : (cxFil X 1).cx.Cycle a := by
    unfold Cx.Cycle
    apply Subtype.ext
    exact cycle_term 1 (τ.d_harmonic ha)
  have hcl : (cxFil X 1).cx.cl a = 0 := hs.elim _ _
  have hz := congrArg ((cxFil X 1).ι.H 1) hcl
  rw [Cx.Hom.H_cl _ hc, map_zero] at hz
  change cls 1 α = 0 at hz
  have hp := (τ.exact_iff (τ.d_harmonic ha)).mpr
    ((cls_eq_zero' hd (τ.d_harmonic ha)).mp hz)
  exact (τ.P_self ha).symm.trans hp

/-- Degree one is the sum of its (1,0) part and the conjugate of a (1,0) part. -/
theorem vanishing_one
    (h : Subsingleton (((holDiff X).cdga.cx.cut 1).cx.Rsections.H 1)) :
    Subsingleton ((holDiff X).cdga.cx.Rsections.H 1) := by
  have ht : Subsingleton ((shFil X 1).cx.Rsections.H 1) :=
    ((shOfHolFil_qiso X 1).rg 1).2.subsingleton
  have hs : Subsingleton ((cxFil X 1).cx.H 1) :=
    (intoFil_qiso_of_paracompact X 1 1).1.subsingleton
  have hdR : Subsingleton ((cx X).H 1) := by
    refine _root_.subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨α,hd,hc,rfl⟩ := cls_surj z
    apply (cls_eq_zero' hd hc).mpr
    apply (τ.exact_iff hc).mp
    have hp := τ.P_deg hd
    have h1 := harmonic_fil_zero τ hs (hp.hproj 1) (hp.type_hproj 1).isFil
      (τ.harmonic_hproj 1 (τ.P_mem _))
    have hb := harmonic_fil_zero τ hs (hp.hproj 0).bar (hp.type_hproj 0).bar.isFil
      (τ.harmonic_bar (τ.harmonic_hproj 0 (τ.P_mem _)))
    have h0 : hproj 0 (τ.P α) = 0 := by rw [← bar_bar (hproj 0 (τ.P α)), hb, map_zero]
    have e : Finset.Icc (0 : ℤ) 1 = {0,1} := by decide
    exact hp.sum_hproj.symm.trans (by simp [e,h0,h1])
  have : Subsingleton ((sh X).cx.Rsections.H 1) := (into_qiso_of_paracompact X 1).2.subsingleton
  exact ((shOfHol_qiso X).rg 1).1.subsingleton

end GenusKahler40
