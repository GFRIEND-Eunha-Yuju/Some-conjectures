import PositiveCornerAtlas
open Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
variable {n E D : Type} [DecidableEq n] [Fintype n]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]

theorem corner_transition {B : Pairing n} {F : E → Filtration n} {G : D → Filtration n}
    {S : Set E} {x : E} (hd : Dense S) {a : E → D} (ha : AnalyticAt ℂ a x)
    {g : Mat n} (hg : B.Isom g)
    (hf : ∀ᶠ y in 𝓝 x, B.Positive (F y) ∧ Horizontal F y)
    (ht : ∀ᶠ z in 𝓝 (a x), B.Positive (G z) ∧ Horizontal G z)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → push g (F y) = G (a y)) :
    ∀ᶠ y in 𝓝 x, push g (F y) = G (a y) := by
  apply corner_agree (B := B) (F := fun y => push g (F y)) (G := fun y => G (a y)) hd _ _ he
  · filter_upwards [hf] with y hy
    exact ⟨Pairing.Positive.push hy.1 hg, Pairing.horizontal_push hy.2 hg.isUnit⟩
  · filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually ht] with y hy hz
    exact ⟨hz.1,hz.2.comp hy⟩

#print axioms corner_transition
end Positive

