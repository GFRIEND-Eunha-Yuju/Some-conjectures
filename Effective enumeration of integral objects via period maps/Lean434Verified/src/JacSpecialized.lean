import JacSpecSupport
import JacPrimitive
import JacSpecKer
import JacMapRadical

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective Q478.External MvPolynomial

namespace Bridge434.Jac

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

noncomputable def expandedIdeal (n : ℕ) (c : Coeff) (q : EqPatch) :
    Ideal (MvPolynomial (Fin (n+1)) ℚ) :=
  Ideal.span {p | p ∈ (expandCoeff c :: q.2.map (expandPoly n)).map
    (decodePoly decodeRat (n+1))}

theorem specialized_span {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    [AlgebraicGeometry.IsReduced X] {π : X ⟶ Sp k} {P : Patch π}
    {c : Coeff} {q : EqPatch} {α : k}
    (hc : c.Represents α) (hq : q.Encodes α P) (l : List (PolyCode OAI.NumberTheory.Transcendence.Effective.RatCode))
    (hgen : Ideal.span {p | p ∈ l.map (decodePoly decodeRat (P.n+1))} =
      (expandedIdeal P.n c q).radical) :
    Ideal.span {p | p ∈ (l.map (decodePoly decodeRat (P.n+1))).map
      (specAt α P.n).toRingHom} = P.ideal := by
  have hk : RingHom.ker (specAt α P.n).toRingHom ≤ expandedIdeal P.n c q := by
    refine (specAt_ker_le α P.n).trans ?_
    rw [Ideal.span_singleton_le_iff_mem, ← decode_expandCoeff_minpoly hc]
    unfold expandedIdeal
    apply Ideal.subset_span
    exact List.mem_map.mpr ⟨expandCoeff c, by simp, rfl⟩
  refine (map_radical_list (specAt α P.n).toRingHom
    (specAt_surjective α P.n (primitive_aeval hc)) (expandedIdeal P.n c q)
    hk _ rfl (l.map (decodePoly decodeRat (P.n+1))) hgen).trans ?_
  exact radical_eq_patch_ideal (Ω := AlgebraicClosure k) P (specSupport P c q α)
    (specSupport_iff hc hq)

end Bridge434.Jac
