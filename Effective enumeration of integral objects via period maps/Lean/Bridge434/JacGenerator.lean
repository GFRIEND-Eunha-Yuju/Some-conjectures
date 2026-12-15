import OAI.NumberTheory.EffectiveVojta.InterpretingHeights

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

namespace Bridge434.Jac

noncomputable section

variable {X : Scheme.{0}} {L : X.Line} {m : ℕ} {v : Fin m → X.Raw}
  (h : L.Generates v)

def rawSection (i : Fin m) : Γ(sheaf L, ⊤) :=
  (lift_global (Iso.refl (sheaf L)) (h.reg i)).choose

theorem rawSection_eq (i : Fin m) :
    raw (Iso.refl (sheaf L)) (rawSection h i) = v i :=
  (lift_global (Iso.refl (sheaf L)) (h.reg i)).choose_spec

def rawGenerator : Generator X where
  L := sheaf L
  line := (represents_sheaf L).line
  n := m
  s := rawSection h
  gen x := by
    obtain ⟨i, hi⟩ := h.exists_isUnit x
    refine ⟨i, (raw_generates (Iso.refl (sheaf L)) (rawSection h i) x trivial).mpr ?_⟩
    rw [rawSection_eq]
    exact hi

theorem rawGenerator_valueLists_eq {R : Type} [CommRing R] [IsLocalRing R]
    (y : X.pt R) :
    (rawGenerator h).valueLists y =
      {vs | ∃ u : Rˣ, vs = List.ofFn (fun i => u.val * y.eval (v i))} := by
  rw [Generator.valueLists_eq (rawGenerator h) (Iso.refl (sheaf L)) y]
  change {vs | ∃ u : Rˣ, vs = List.ofFn (fun i =>
    u.val * y.eval (raw (Iso.refl (sheaf L)) (rawSection h i)))} = _
  simp only [rawSection_eq]

end

end Bridge434.Jac
