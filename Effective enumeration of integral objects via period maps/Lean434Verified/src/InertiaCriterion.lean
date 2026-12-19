import InertiaNat
import InertiaTower
import InertiaRestrict
import InertiaCard

open NumberField

namespace Bridge434.Inertia

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (L : IntermediateField K E)

theorem inertia_order_tower (v : Ideal (𝓞 K)) (p : Ideal (𝓞 L)) (w : Ideal (𝓞 E))
    [w.IsPrime] [w.LiesOver v] [w.LiesOver p] (hw : w ≠ ⊥) :
    Nat.card (w.inertia Gal(E/K)) =
      p.ramificationIdx (𝓞 K) * Nat.card ↥(w.inertia Gal(E/K) ⊓ L.fixingSubgroup) := by
  letI : IsGalois L E := IsGalois.tower_top_of_isGalois K L E
  rw [card_inertia_inf L w, inertia_card K E v w hw, inertia_card L E p w hw,
    ramification_tower L p w]

theorem ramification_one_iff (v : Ideal (𝓞 K)) (p : Ideal (𝓞 L)) (w : Ideal (𝓞 E))
    [w.IsPrime] [w.LiesOver v] [w.LiesOver p] (hw : w ≠ ⊥) :
    p.ramificationIdx (𝓞 K) = 1 ↔ w.inertia Gal(E/K) ≤ L.fixingSubgroup :=
  index_one_iff _ _ _ (inertia_order_tower L v p w hw)

theorem under_ramification_one_iff (w : Ideal (𝓞 E)) [w.IsPrime] (hw : w ≠ ⊥) :
    (w.under (𝓞 L)).ramificationIdx (𝓞 K) = 1 ↔
      w.inertia Gal(E/K) ≤ L.fixingSubgroup :=
  ramification_one_iff L (w.under (𝓞 K)) (w.under (𝓞 L)) w hw

#print axioms under_ramification_one_iff
end Bridge434.Inertia
