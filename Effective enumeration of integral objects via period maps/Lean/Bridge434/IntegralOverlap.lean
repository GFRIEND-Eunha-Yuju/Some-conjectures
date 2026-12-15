import OAI.NumberTheory.Transcendence.Deep.PBC.Integral

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434

universe u

variable {X Y A B C : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]

theorem overlap_llp (hf : IntegralLLP f) (a : A ⟶ Y) (b : B ⟶ Y)
    [Smooth a] [Smooth b] :
    IntegralLLP (pullback.snd f (pullback.fst a b ≫ a)) :=
  hf.pullback_snd _

theorem triple_overlap_llp (hf : IntegralLLP f) (a : A ⟶ Y) (b : B ⟶ Y) (c : C ⟶ Y)
    [Smooth a] [Smooth b] [Smooth c] :
    IntegralLLP (pullback.snd f
      (pullback.fst (pullback.fst a b ≫ a) c ≫ (pullback.fst a b ≫ a))) :=
  overlap_llp hf (pullback.fst a b ≫ a) c

end Bridge434
