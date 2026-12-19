import TestTop60Chart
import TestTop60Bridge

/-! The actual sheaf comparison for a simple normal crossings compactification.
No Hodge comparison or hypothesis about the complement is used here. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry Function OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 3500

private lemma natural_smul {X : Scheme.{0}} {M N : ModSh.{0,0,0} X.𝒪}
    {L : X.Line} {a : X.Raw} (ha : L.Reg a) (b : M.Equiv N) :
    (b.twist L).toHom.comp (M.smulMap a ha) = (N.smulMap a ha).comp b.toHom := by
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun u ↦ ?_)
  exact map_smul (b x) (a x) u

variable {K : Type} [Field K] (B : SNC K) {d : ℕ}

/-- With any presentation of the full boundary, division of the natural
map by its Cartier section is an isomorphism. -/
theorem compare_piece (hd : ∀ x, B.bar.π.rdim x ≤ d)
    {L : B.bar.X.Line} {a : B.bar.X.Raw} (ha : L.Reg a)
    (he : ∀ x, (boundaryIdeal B).stalk x = Ideal.span {a x}) :
    ∃ e : ((plainForms B d).twist L).Equiv (logForms B d),
      e.toHom.comp ((plainForms B d).smulMap a ha) = toLog B d :=
  divide_twist (toLog B d) ha (fun x ↦ toLog_image B x (hd x) (he x))

/-- Exterior power of *ordinary* differentials on the compactification. -/
abbrev ordinaryWedge (d : ℕ) := (plainFam B).diff.omega.exterior d

/-- Twisting the ordinary exterior power by the full boundary gives the
logarithmic de Rham term. Multiplication becomes the original comparison
of wedges, not an unspecified map up to units. -/
theorem compare_wedge (hd : ∀ x, B.bar.π.rdim x ≤ d) :
    ∃ (L : B.bar.X.Line) (a : B.bar.X.Raw) (ha : L.Reg a)
      (e : ((ordinaryWedge B d).twist L).Equiv (logForms B d)),
      (∀ x, (boundaryIdeal B).stalk x = Ideal.span {a x}) ∧
      e.toHom.comp ((ordinaryWedge B d).smulMap a ha) =
        (toLog B d).comp ((plainFam B).diff.exteriorPiece d).toHom := by
  obtain ⟨L,a,ha,he⟩ := (boundary_cartier B).exists_line
  obtain ⟨f,hf⟩ := compare_piece B hd ha he
  let b := (plainFam B).diff.exteriorPiece d
  refine ⟨L,a,ha,(b.twist L).trans f,he,?_⟩
  rw [← hf]
  exact congrArg (fun g ↦ f.toHom.comp g) (natural_smul ha b)

end Q478.Top60
