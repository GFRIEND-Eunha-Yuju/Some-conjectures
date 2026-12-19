import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
import Mathlib.AlgebraicGeometry.Limits

/-! The root functor of a section of a power of a fixed line bundle.
No generation hypothesis. Maps to a representing scheme remember the actual section,
not merely its zero locus or a section up to a unit. -/
noncomputable section
namespace Q478.Power60.Cyclic
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y U V T : Scheme.{0}}

/-- A root on an arbitrary test scheme over `X`. -/
structure Root (M : X.Line) (m : ℕ) (s : X.Raw) (f : T ⟶ X) (a : T.Raw) : Prop where
  reg : (f.lineMap M).Reg a
  pow : a ^ m = f.rawMap s

/-- Representability, with the universal root specified. -/
structure Represents (M : X.Line) (m : ℕ) (s : X.Raw) (p : Y ⟶ X) (t : Y.Raw) : Prop where
  root : Root M m s p t
  lift : ∀ {T : Scheme.{0}} (f : T ⟶ X) (a : T.Raw), Root M m s f a →
    ∃! g : T ⟶ Y, g ≫ p = f ∧ g.rawMap t = a

variable {M : X.Line} {m : ℕ} {s : X.Raw} {p : Y ⟶ X} {t : Y.Raw}
  {i : U ⟶ X} {q : V ⟶ U} {v : V ⟶ Y} {b : V.Raw}

lemma Root.pull (h : Root M m s p t) (g : T ⟶ Y) : Root M m s (g ≫ p) (g.rawMap t) := by
  constructor
  · rw [Scheme.Hom.comp_lineMap]; exact h.reg.pull g
  · rw [← map_pow, h.pow, Scheme.Hom.comp_rawMap]; rfl

lemma root_comp_iff (f : T ⟶ U) (i : U ⟶ X) (a : T.Raw) :
    Root M m s (f ≫ i) a ↔ Root (i.lineMap M) m (i.rawMap s) f a := by
  constructor <;> rintro ⟨h, e⟩ <;> constructor
  · rw [Scheme.Hom.comp_lineMap] at h; exact h
  · rw [Scheme.Hom.comp_rawMap] at e; exact e
  · rw [Scheme.Hom.comp_lineMap]; exact h
  · rw [Scheme.Hom.comp_rawMap]; exact e

namespace Represents

lemma hom_ext (h : Represents M m s p t) {g k : T ⟶ Y}
    (e : g ≫ p = k ≫ p) (u : g.rawMap t = k.rawMap t) : g = k :=
  (h.lift _ _ (h.root.pull k)).unique ⟨e, u⟩ ⟨rfl, rfl⟩

/-- Any square of representing objects preserving the roots is Cartesian. -/
lemma isPullback (h : Represents M m s p t)
    (h' : Represents (i.lineMap M) m (i.rawMap s) q b)
    (w : v ≫ p = q ≫ i) (e : v.rawMap t = b) : IsPullback v q p i := by
  refine IsPullback.mk' w ?_ ?_
  · intro T a c h₁ h₂
    apply h'.hom_ext h₂
    rw [← e, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, h₁,
      Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  · intro T a c h₁
    have ha := h.root.pull a
    rw [h₁, root_comp_iff] at ha
    obtain ⟨d, ⟨hd, ed⟩, _⟩ := h'.lift c _ ha
    exact ⟨d, h.hom_ext (by rw [Category.assoc, w, ← Category.assoc, hd, h₁])
      (by rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, e, ed]), hd⟩

/-- The universal property persists under every base change, including non-flat ones. -/
lemma baseChange (h : Represents M m s p t) (sq : IsPullback v q p i) :
    Represents (i.lineMap M) m (i.rawMap s) q (v.rawMap t) := by
  have hv := h.root.pull v
  rw [sq.w, root_comp_iff] at hv
  refine ⟨hv, ?_⟩
  intro T f a ha
  obtain ⟨g, ⟨eg, hg⟩, _⟩ := h.lift (f ≫ i) a ((root_comp_iff f i a).mpr ha)
  refine ⟨sq.lift g f eg, ⟨sq.lift_snd .., ?_⟩, ?_⟩
  · rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, sq.lift_fst, hg]
  · rintro k ⟨ek, hk⟩
    apply sq.hom_ext
    · rw [sq.lift_fst]
      apply h.hom_ext
      · rw [Category.assoc, sq.w, ← Category.assoc, ek, eg]
      · rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, hk, hg]
    · rw [sq.lift_snd, ek]

end Represents

/-- The opens carrying an actual frame form a neighbourhood basis. -/
lemma exists_frame_open (M : X.Line) {x : X} {W : X.Opens} (hx : x ∈ W) :
    ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧ ∃ u : X.Rawˣ, M.RegOn U u.val := by
  obtain ⟨u, hu⟩ := M.exists_frame' x
  obtain ⟨U, hxU, hU⟩ := hu.exists_regOn
  exact ⟨U ⊓ W, ⟨hxU, hx⟩, inf_le_right, u, hU.mono (fun _ h ↦ h.1)⟩

#print axioms Represents.isPullback
#print axioms Represents.baseChange
#print axioms exists_frame_open
end Q478.Power60.Cyclic
