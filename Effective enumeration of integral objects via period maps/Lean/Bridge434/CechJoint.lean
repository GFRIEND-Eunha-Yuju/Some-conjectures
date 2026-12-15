import CechAtlas
import CechDelta
import CechFaces

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

namespace Bridge434.Cech

universe u
noncomputable section
set_option maxHeartbeats 1600000

variable {S X A T : Scheme.{u}} (D : Atlas S) (f : X ⟶ S) (a : A ⟶ S)



def onDiag := restrictMap f (p := a) (q := base a) (diag a)
  (by change diag a ≫ p1 a ≫ a = a
      rw [← Category.assoc, diag_p1, Category.id_comp])

def on12 := restrictMap f (p := tripleBase a) (q := base a) (p12 a) (p12_base a)

def on23 := restrictMap f (p := tripleBase a) (q := base a) (p23 a)
  (by change p23 a ≫ p1 a ≫ a = p12 a ≫ p1 a ≫ a
      rw [← Category.assoc, p23_p1, ← Category.assoc, p12_p1, q2_base, q1_base])

def on13 := restrictMap f (p := tripleBase a) (q := base a) (p13 a)
  (by change p13 a ≫ p1 a ≫ a = p12 a ≫ p1 a ≫ a
      rw [← Category.assoc, p13_p1, ← Category.assoc, p12_p1])

def Composes (b c d : T ⟶ D.R) : Prop :=
  ∃ h : b ≫ D.t = c ≫ D.s, D.join b c h = d

theorem restrict_arrow {Y Z : Scheme.{u}} {p : Y ⟶ S} {q : Z ⟶ S}
    (g : Y ⟶ Z) (hg : g ≫ q = p) (b : Z ⟶ D.R)
    {r : pullback f q ⟶ D.R} (hb : pullback.snd f q ≫ b = r) :
    restrictMap f g hg ≫ r = pullback.snd f p ≫ g ≫ b := by
  rw [← hb, ← Category.assoc, restrictMap_snd, Category.assoc]

/-- The object on the atlas is fixed. Only the arrow and its two laws
are given on the restriction along f. -/
theorem extendDatum [QuasiCompact f] [QuasiSeparated f] [Smooth a]
    (hf : IntegralLLP f) (x : A ⟶ D.U) (hx : x ≫ D.p = a)
    (r : pullback f (base a) ⟶ D.R)
    (hs : r ≫ D.s = pullback.snd f (base a) ≫ p1 a ≫ x)
    (ht : r ≫ D.t = pullback.snd f (base a) ≫ p2 a ≫ x)
    (hu : onDiag f a ≫ r = pullback.snd f a ≫ x ≫ D.unit)
    (hc : Composes D (on12 f a ≫ r) (on23 f a ≫ r) (on13 f a ≫ r)) :
    ∃! d : Datum D a, d.obj = x ∧ pullback.snd f (base a) ≫ d.arrow = r := by
  have hp : IntegralLLP (pullback.snd f (base a)) := overlap_llp hf a a
  have ht3 : IntegralLLP (pullback.snd f (tripleBase a)) := triple_overlap_llp hf a a a
  obtain ⟨b, ⟨hb, bs, bt⟩, uniq⟩ :=
    arrow_extend D.s D.t D.over hp (p1 a ≫ x) (p2 a ≫ x)
      (by simp only [Category.assoc, hx, p1_base]) r hs ht
  have bu : diag a ≫ b = x ≫ D.unit := by
    apply arrow_unique D.s D.t D.over (hf.pullback_snd a)
    · simp only [Category.assoc, bs, diag_p1_assoc, Category.comp_id, Atlas.unit_s]
    · simp only [Category.assoc, bt, diag_p2_assoc, Category.comp_id, Atlas.unit_t]
    · unfold onDiag at hu
      rw [restrict_arrow D f _ _ b hb] at hu
      exact hu
  have mid : (p12 a ≫ b) ≫ D.t = (p23 a ≫ b) ≫ D.s := by
    simp only [Category.assoc, bt, bs, p12_p2_assoc, p23_p1_assoc]
  have bc : D.join (p12 a ≫ b) (p23 a ≫ b) mid = p13 a ≫ b := by
    apply arrow_unique D.s D.t D.over ht3
    · rw [Atlas.join_s]
      simp only [Category.assoc, bs, p12_p1_assoc, p13_p1_assoc]
    · rw [Atlas.join_t]
      simp only [Category.assoc, bt, p23_p2_assoc, p13_p2_assoc]
    · unfold on12 on23 on13 at hc
      simp only [← hb, restrictMap_snd_assoc] at hc
      rw [Atlas.pre_join]
      exact hc.choose_spec
  refine ⟨⟨x, hx, b, bs, bt, bu, bc⟩, ⟨rfl, hb⟩, ?_⟩
  rintro ⟨y, hy, c, cs, ct, cu, cc⟩ ⟨hxy, hr⟩
  change y = x at hxy
  subst y
  have he := uniq c ⟨hr, cs, ct⟩
  subst c
  rfl

end
end Bridge434.Cech


