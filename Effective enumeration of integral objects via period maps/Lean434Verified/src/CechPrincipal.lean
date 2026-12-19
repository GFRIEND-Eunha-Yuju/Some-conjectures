import CechAction
import CechPull
import CechDivision
import CechAnchor
import CechUnique

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000
variable {S A T : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} [GroupoidLaws D]

theorem Datum.Frame.principal [EffectiveEpi (pullback.fst b a)] (F G : d.Frame b) :
    ∃! r : T ⟶ D.R, ∃ hr : G.CanAct r, G.act r hr = F := by
  obtain ⟨r, hr, hu⟩ := F.division_unique G
  have ha : G.CanAct r := by
    intro V g x h
    rw [hr g x h]
    simp only [Datum.Frame.localDivision, Atlas.divide, Atlas.join_t, Category.assoc,
      Atlas.inv_t]
  refine ⟨r, ⟨ha, ?_⟩, ?_⟩
  · apply Datum.Frame.ext
    intro V g x h
    dsimp only [Datum.Frame.act]
    refine Eq.trans ?_ (divide_join (D := D) (F.val g x h) (G.val g x h)
      (by rw [F.target, G.target]))
    congr 1 <;> exact hr g x h
  · rintro s ⟨hs, rfl⟩
    apply hu
    intro V g x h
    exact (join_divide (D := D) (g ≫ s) (G.val g x h) (hs g x h)).symm

def Datum.canonicalFrame (e : Datum D a) : e.Frame a where
  val g x h := e.transport g x h
  target g x h := e.transport_t g x h
  natural k g x h := e.pre_transport k g x h
  changeLift g x y h j := e.transport_comp g x y h (h.symm.trans j)

theorem Datum.canonicalFrame_transition (e : Datum D a) :
    e.canonicalFrame.val (p1 a) (p2 a) (p1_base a) = e.arrow := by
  have he : pullback.lift (p1 a) (p2 a) (p1_base a) = 𝟙 (pair a) := by
    apply pullback.hom_ext <;>
      simp only [p1, p2, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
  dsimp only [Datum.canonicalFrame, Datum.transport]
  rw [he, Category.id_comp]

#print axioms Datum.Frame.principal
#print axioms Datum.canonicalFrame_transition
end
end Bridge434.Cech

