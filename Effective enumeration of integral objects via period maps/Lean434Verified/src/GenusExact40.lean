import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.Geo.Log.FormDegree
import OAI.NumberTheory.Transcendence.Geo.Log.HolDiagram

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace GenusExact40

/-- In the cut sequence, the connecting map on H¹ is both injective and zero. -/
theorem subsingleton_term_H1 {S : Site} (T : CxSh.{0} S) (h : T.IsGE 0)
    (h1 : Subsingleton (T.Rsections.H 1))
    (h2 : Function.Injective ((T.cut 1).ι.rg.H 2)) :
    Subsingleton ((T.term 0).H 1) := by
  have s := (CxSh.cut.shortExact T (show 0 + 1 = 1 from rfl)).rg
  have h0 : Subsingleton ((T.cut 0).cx.Rsections.H 1) :=
    ((CxSh.cut.ι_qiso h).rg 1).injective.subsingleton
  have e : (1 : ℤ) + 1 = 2 := rfl
  have hi := Cx.inj_of_exact_zero (s.exact_right e) h0
  have hz (x : (T.term 0).H 1) : s.δ e x = 0 := by
    have hx := (s.exact_left e (s.δ e x)).mpr ⟨x, rfl⟩
    have ht := congrArg ((T.cut 0).ι.rg.H 2) hx
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
      CxSh.Subcomplex.ι_inclusion, map_zero] at ht
    exact (map_eq_zero_iff _ h2).mp ht
  exact ⟨fun x y ↦ hi ((hz x).trans (hz y).symm)⟩

/-- Apply the cut sequence to holomorphic forms and identify degree zero with 𝒪. -/
theorem subsingleton_hol_H1 (X : Type) [TopologicalSpace X] [Plots X]
    (h1 : Subsingleton ((holDiff X).cdga.cx.Rsections.H 1))
    (h2 : Function.Injective (((holDiff X).cdga.cx.cut 1).ι.rg.H 2)) :
    Subsingleton ((HolSheaf X).toAbSh.H 1) := by
  have := subsingleton_term_H1 (holDiff X).cdga.cx (holDiff X).isGE h1 h2
  let b : (HolSheaf X).toAbSh.Hom ((holDiff X).cdga.cx.term 0) :=
    (holDiff X).base.toHom.toAbSh
  exact (b.bijective_H (fun x ↦ ((holDiff X).base x).bijective) 1).injective.subsingleton

end GenusExact40
