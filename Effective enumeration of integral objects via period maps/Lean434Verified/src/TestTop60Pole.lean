import TestTop60Log
import OAI.NumberTheory.Transcendence.Geo.Log.VB
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh

/-! Cohomological injectivity for arbitrary extra poles on the same support,
and positive-degree vanishing when the complement is affine. -/
noncomputable section
namespace Q478.Top60
open CategoryTheory AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
set_option autoImplicit false
set_option maxHeartbeats 130000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

section
variable {X Y : Scheme.{0}} {M P : ModSh.{0,0,0} X.𝒪} {N : ModSh.{0,0,0} Y.𝒪}

/-- On the open image of `j` a stalkwise isomorphism suffices. Neither
coherence of `P` nor any condition at the other points is necessary. -/
private lemma supported {j : Y ⟶ X} [IsOpenImmersion j]
    (r : ModSh.Map j.map𝒪 M N) (u : M.Hom P) (hu : ∀ y, Bijective (u (j y)))
    (q : ℤ) (hr : Injective (r.H q)) : Injective (u.H q) := by
  let U : X.Opens := ⟨Set.range j, j.isOpenEmbedding.isOpen_range⟩
  let W := (TopSite X).yon U
  let k := (TopSite.map j.cts).pieceOpen (U := U) (fun y => Set.mem_range_self y)
  have hb : Bijective (u.HOn W q) := by
    apply u.bijective_HOn
    rintro x ⟨hx⟩
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range j from hx)
    exact hu y
  have e : (r.HOn k q).comp (M.resH W.toUnit q) = r.H q :=
    (r.HOn_post k W.toUnit q).symm
  intro a b h
  apply hr
  rw [← e, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  apply congrArg (r.HOn k q)
  apply hb.injective
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, u.HOn_res W.toUnit q]
  exact congrArg (P.resH W.toUnit q) h
end

variable {K : Type} [Field K] (B : SNC K) {d : ℕ}

lemma logForms_qc (d : ℕ) : (logForms B d).QC := by
  let : LogSch.DivisorFacts := LogSch.DivisorFacts.assemblyStep
  exact (B.boundary.vb.piece d).qc

lemma openForms_qc (d : ℕ) : (((LogFam.ofSFT (Sp K)).obj B.U).diff.piece d).QC := by
  have h := ((LogFam.ofSFT (Sp K)).obj B.U).vb_of_strict (LogSch.unitsMap_strict B.U.π)
    (inferInstanceAs (Smooth B.U.π))
  exact (h.piece d).qc

variable [HodgeComparison] (s : K →+* ℂ)
include s

/-- In particular, any map adding poles along a divisor supported on the
SNC boundary is injective on all cohomology groups of top log forms. -/
theorem pole_injective (hd : ∀ x, B.bar.π.rdim x ≤ d)
    {P : ModSh.{0,0,0} B.bar.X.𝒪} (u : (logForms B d).Hom P)
    (hu : ∀ x, (∀ i, x ∉ (B.D i).support) → Bijective (u x)) (q : ℤ) :
    Injective (u.H q) :=
  supported (j := B.j.hom) (openForms B d) u
    (fun y => hu _ ((B.range _).mp (Set.mem_range_self y))) q (openForms_injective B s hd q)

/-- Affine complement: all positive cohomology of the top logarithmic
forms vanishes, with no additional ampleness or high-twist hypothesis. -/
theorem log_acyclic [IsAffine B.U.X] (hd : ∀ x, B.bar.π.rdim x ≤ d) :
    (logForms B d).Acyclic := by
  intro q hq
  let : IsAffine ((LogFam.ofSFT (Sp K)).obj B.U).total.X := inferInstanceAs (IsAffine B.U.X)
  exact @Injective.subsingleton _ _ _ (openForms_injective B s hd q)
    ((openForms_qc B d).acyclic q hq)

end Q478.Top60
