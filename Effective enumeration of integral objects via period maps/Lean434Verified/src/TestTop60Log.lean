import TestTop60Open
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
import OAI.NumberTheory.Transcendence.Geo.Log.Wedge
import OAI.NumberTheory.Transcendence.Geo.Log.Open

/-! Highest logarithmic forms on a projective SNC pair. The open side is
ordinary algebraic de Rham, not its Deligne extension. Only the compact
logarithmic side uses filtered injectivity. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry Opposite Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.DiffSpace
set_option autoImplicit false
set_option maxHeartbeats 65000

variable {K : Type} [Field K] (B : SNC K) {d : ℕ}

/-- The sheaf Ωᵈ(log D) on the actual compactification, with the divisorial
log structure of precisely `B.j`. -/
abbrev logForms (d : ℕ) : ModSh.{0,0,0} B.bar.X.𝒪 := B.family.diff.piece d

/-- Restriction to ordinary forms of the complement. -/
abbrev openForms (d : ℕ) := B.logJ.allows.pieceMap (d : ℤ)

lemma log_le (hd : ∀ x, B.bar.π.rdim x ≤ d) : B.family.diff.cdga.cx.IsLE d := by
  let : LogSch.DivisorFacts := LogSch.DivisorFacts.assemblyStep
  intro x i hi
  obtain ⟨b⟩ := (B.boundary.freeAt x).exists_basis
  apply (B.family.diff.stalk x).piece_subsingleton b
  change (Nat.card (Fin (B.bar.π.rdim x)) : ℤ) < i
  rw [Nat.card_fin]
  exact lt_of_le_of_lt (by exact_mod_cast hd x) hi

lemma open_le (hd : ∀ x, B.bar.π.rdim x ≤ d) :
    ((LogFam.ofSFT (Sp K)).obj B.U).diff.cdga.cx.IsLE d := by
  intro y i hi
  let : IsOpenImmersion B.logJ.hom.hom := inferInstanceAs (IsOpenImmersion B.j.hom)
  exact @Surjective.subsingleton _ _ _ (log_le B hd (B.j.hom y) i hi)
    (B.logJ.bijective_stalk_open B.logJ_strict y i).surjective

attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god CxSh.Arrow.rg

attribute [local irreducible] derived derivedF incF DiffSpace.Theory.map DiffSpace.Theory.obj
attribute [local implicit_reducible] SnPair.openF

def logTopEquiv (hd : ∀ x, B.bar.π.rdim x ≤ d) (q : ℤ) :
    ((LogF K d).obj (op B)).H (q+d) ≃+ (logForms B d).H q :=
  pieceEquiv (A := B.family.space) (log_le B hd) q

section
variable [HodgeComparison] (s : K →+* ℂ)
include s

/-- Detection on the open in total de Rham cohomology for every Hodge step. -/
lemma log_detect (i p : ℤ) : Injective (fun x =>
    ((LogOpen K).snAt B).H i (((Loginc K p).app (op B)).H i x)) := by
  let : CharZero K := s.charZero
  exact (LogOpen_qiso (op B) i).injective.comp (Cell.injective_Loginc s i p B)

/-- The target is the *naive* stupid cut on the open; no assumption on its
Hodge spectral sequence, nor an assumption that the boundary is empty. -/
lemma log_cut_injective (i p : ℤ) :
    Injective (((logsOpen (derivedF p) K).snAt B).H i) := by
  intro a b e
  apply log_detect B s i p
  exact (Cell.log_inc_open i p B a).trans
    ((congrArg (((Ninc K p).app (op B.U)).H i) e).trans (Cell.log_inc_open i p B b).symm)

/-- Positive degrees included. Only the upper bound on the relative
 dimension is needed; components of smaller dimension cause no problem. -/
theorem openForms_injective (hd : ∀ x, B.bar.π.rdim x ≤ d) (q : ℤ) :
    Injective ((openForms B d).H q) := by
  exact piece_injective B.logJ.space (log_le B hd) (open_le B hd) q
    (log_cut_injective B s (q+d) d)

end
end Q478.Top60
