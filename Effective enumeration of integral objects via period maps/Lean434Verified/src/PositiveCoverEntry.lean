import PositiveCoverFormula

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Geo MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe

theorem Transfers.coverEntry {X Y : Type} [SACoord X] {k m n l : ℕ}
    (i : Y → X) (d : Fin m) (s : Bool) (j : Fin n) (a : Fin l)
    (C : Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar)
    (x : X → Fin k → ℂ) (w : X → Fin m → ℂ) (u v : X → Fin n → ℂ) (L : X → Fin l → ℂ)
    (x' : Y → Fin k → qbar) (w' : Y → Fin m → qbar) (u' v' : Y → Fin n → qbar)
    (L' : Y → Fin l → qbar)
    (hx : SA ∅ x) (hw : SA ∅ w) (hu : SA ∅ u) (hv : SA ∅ v) (hL : SA ∅ L)
    (ex : ∀ y t, x (i y) t = (x' y t : ℂ)) (ew : ∀ y t, w (i y) t = (w' y t : ℂ))
    (eu : ∀ y t, u (i y) t = (u' y t : ℂ)) (ev : ∀ y t, v (i y) t = (v' y t : ℂ))
    (eL : ∀ y t, L (i y) t = (L' y t : ℂ)) :
    Transfers i
      (fun t => (if s then u t j else v t j) * L t a =
        ∑ b, aeval (Sum.elim (x t) (fun z => w t z / w t d)) (C b) * L t b)
      (fun t => (if s then u' t j else v' t j) * L' t a =
        ∑ b, aeval (Sum.elim (x' t) (fun z => w' t z / w' t d)) (C b) * L' t b) := by
  constructor
  · have hs : SA ∅ (fun t => if s then u t j else v t j) := by
      cases s
      · exact hv.app j
      · exact hu.app j
    have hcoord : SA ∅ (fun t => Sum.elim (x t) (fun z => w t z / w t d)) := by
      apply SA.pi
      rintro (z|z)
      · exact hx.app z
      · exact (hw.app z).div (hw.app d)
    apply (hs.mul (hL.app a)).eq
    apply SA.sum
    intro b _
    exact (sa_aeval (C b) hcoord).mul (hL.app b)
  · intro y _
    have hcoord : Sum.elim (x (i y)) (fun z => w (i y) z / w (i y) d) =
        fun z => algebraMap qbar ℂ (Sum.elim (x' y) (fun t => w' y t / w' y d) z) := by
      funext z
      cases z with
      | inl t => exact ex y t
      | inr t =>
        change w (i y) t / w (i y) d = algebraMap qbar ℂ (w' y t / w' y d)
        rw [map_div₀, ew, ew]
        <;> rfl
    have he (b : Fin l) : algebraMap qbar ℂ
        (aeval (Sum.elim (x' y) (fun z => w' y z / w' y d)) (C b)) =
        aeval (Sum.elim (x (i y)) (fun z => w (i y) z / w (i y) d)) (C b) := by
      rw [hcoord]
      exact map_eval₂Hom (algebraMap qbar qbar)
        (Sum.elim (x' y) (fun z => w' y z / w' y d)) (algebraMap qbar ℂ) (C b)
    refine Iff.trans ?_ (algebraMap qbar ℂ).injective.eq_iff
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_sum, he, eu, ev, eL]
      <;> rfl

#print axioms Transfers.coverEntry
end
end Positive
