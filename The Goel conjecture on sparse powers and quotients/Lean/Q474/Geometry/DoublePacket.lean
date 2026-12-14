import Q474.Geometry.PacketBound

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
noncomputable section
set_option synthInstance.maxSize 5000

set_option maxHeartbeats 3000000 in
theorem effective_double_packet :
    Can (INPUT (rel : List Rational.Code) (q : EqProjective) (i : ℕ)
        (h₁ h₂ g : HeightCode) (ps qs : List Poly) (d l : ℕ),
      ALL (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [IsIntegral X]
        (π : X ⟶ sp K) [Smooth π] [IsProjective π]
        (B D : X.IdealSheafData) (nc₁ : HasNormalCrossings B) (nc₂ : HasNormalCrossings D)
        (A : X.Modules) (line : IsLine A) (big : Big π A)
        (H₁ : Presentation (FixedRank.logCanonicalBundle π B))
        (H₂ : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
        (first : Homogeneous π B.support) (second : Homogeneous π D.support)
        (e : ProjectiveEmbedding π) (j : Fin e.n) (_ : i = j.val)
        (hp : ((e.patch j).U : Set X).Nonempty) (hd : 0 < d)
        (a : K) (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : Rational.Relation a rel) (_ : q.Encodes a e)
        (_ : H₁.Realizes (𝟙 X) (e.patch j) a h₁)
        (_ : H₂.Realizes (𝟙 X) (e.patch j) a h₂)
        (_ : G.Realizes (𝟙 X) (e.patch j) a g)
        (_ : first.HasCode a (e.patch j) (chartContact e.n ps))
        (_ : second.HasCode a (e.patch j) (chartContact e.n qs)),
      FIND v : Poly × Poly × ℕ,
        doublePacketBound π B D H₁ H₂ G first second (e.patch j) a l d v) := by
  eff_intro rel q i h₁ h₂ g ps qs d l K _ _ X _ π _ _ B D nc₁ nc₂ A line big
    H₁ H₂ G first second e j hij hp hd a ha hr hq hh₁ hh₂ hg hc₁ hc₂
  subst i
  let P := projectiveInput π B nc₁ A line big H₁ G (Sum.inr first) (e.patch j) hp
    (1 / (d : ℚ)) (by positivity)
  let Q := projectiveInput π D nc₂ A line big H₂ G (Sum.inr second) (e.patch j) hp
    (1 / (d : ℚ)) (by positivity)
  have hP := chartPacket_encoded π B nc₁ A line big H₁ G first e j hp d hd a rel q
    h₁ g ps ha hr hq hh₁ hg hc₁
  have hQ := chartPacket_encoded π D nc₂ A line big H₂ G second e j hp d hd a rel q
    h₂ g qs ha hr hq hh₂ hg hc₂
  eff_obtain u hu := effective_solver_cut (chartPacket rel q j h₁ g ps d) ⟨P,a,hP⟩
  · eff_apply effective_chartPacket rel q j.val h₁ g ps d <;> eff
  eff_obtain v hv := effective_solver_cut (chartPacket rel q j h₂ g qs d) ⟨Q,a,hQ⟩
  · eff_apply effective_chartPacket rel q j.val h₂ g qs d <;> eff
  eff_use (u.1.2,v.1.2,l*u.2.toNat+v.2.toNat)
  · eff
  exact combine_packets π B D H₁ H₂ G first second (e.patch j) a l d
    (u.1.2,u.2.toNat) (v.1.2,v.2.toNat)
    (packet_bound π B nc₁ A line big H₁ G (Sum.inr first) (e.patch j) hp d hd a
      u.1 u.2 hu.1 (hu.2 P a hP))
    (packet_bound π D nc₂ A line big H₂ G (Sum.inr second) (e.patch j) hp d hd a
      v.1 v.2 hv.1 (hv.2 Q a hQ))

end
end Q474.Geometry
