import Q474.Counter.TorusContactTail
import Q474.Counter.LabelSupport
import Q474.Geometry.PacketBound

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers OAI.NumberTheory.Vojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open scoped Classical NumberField
namespace Q474.Counter
noncomputable section
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
    {n : ℕ} {X Y : SchFT K}
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))
local instance groundNumberTail : NumberField (ground K) := NumberField.of_module_finite K _

def liftedContactTail (g : α → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    (j : T ⟶ X.X) (q : Y ⟶ X)
    (I J : Y.X.IdealSheafData) {A : Y.X.Modules}
    (H₁ : Presentation (FixedRank.logCanonicalBundle Y.π I))
    (H₂ : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
    (Q : Patch Y.π) (a : K) (l B : ℕ) (v : Poly × Poly × ℕ) : Prop :=
  ∀ m : ℕ, B < m → ∃ y : Y.X.pt K,
      Y.π.pt y = Sp.pt (RingHom.id K) ∧ q.hom.pt y = j.pt (torusOrbit g hg m) ∧
      y.support ∈ ((Q.outside a v.1 : Set Y.X) ∩ (Q.outside a v.2.1 : Set Y.X)) ∧
      (y.support ∉ I.support → y.support ∉ J.support →
      (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
        (torusOrbit g hg m).toRingHom (single u.val 1))) ≤
        (l : ℝ) * H₁.height y + H₂.height y ∧
      G.height y = projectiveHeight (fun i : Option (Option α) =>
        i.elim 1 (fun u => (torusOrbit g hg m).toRingHom
          (single (Pi.basisFun ℤ (Option α) u) 1))))

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3500000 in
theorem torusContactTail_of_doublePacket (g : α → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    (j : T ⟶ X.X) (q : Y ⟶ X)
    (I J : Y.X.IdealSheafData) {A : Y.X.Modules}
    (H₁ : Presentation (FixedRank.logCanonicalBundle Y.π I))
    (H₂ : Presentation (FixedRank.logCanonicalBundle Y.π J)) (G : Presentation A)
    (first : Homogeneous Y.π I.support) (second : Homogeneous Y.π J.support)
    (Q : Patch Y.π) (a : K) (l d B : ℕ) (v : Poly × Poly × ℕ)
    (hp : doublePacketBound Y.π I J H₁ H₂ G first second Q a l d v)
    (hs : LabelSupport j q I.support 1 ∧ LabelSupport j q J.support (∏ i, p i))
    (hz : ∀ m : ℕ, B < m → ∀ i, torusEvaluation (orbitTuple g hg m) (p i) ≠ 0)
    (hlift : liftedContactTail g hg p j q I J H₁ H₂ G Q a l B v) :
    torusContactTail (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv
      g hg p l d v.2.2 B j q first second := by
  intro m hm
  obtain ⟨y,hy,hq,ho,height⟩ := hlift m hm
  obtain ⟨hI,hJ⟩ := (labelSupport_pair j q I.support J.support p).mp hs
  have hi := hI K (torusOrbit g hg m) y hq
  have hj : y.support ∉ J.support := by
    intro hd
    obtain ⟨i,he⟩ := hJ K (torusOrbit g hg m) y hq hd
    rw [torusOrbit,Sp.toRingHom_pt] at he
    exact hz m hm i he
  obtain ⟨h₁,h₂⟩ := height hi hj
  have hh := hp.2.2 y hy ho hi hj
  rw [h₂] at hh
  refine ⟨y.map (algebraMap K (ground K)),?_,h₁.trans hh⟩
  have he : (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv.toRingHom =
      algebraMap K (ground K) := by
    apply RingHom.ext
    intro x
    have eq := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.commutes x
    rw [Algebra.algebraMap_self_apply] at eq
    exact eq
  rw [he,Scheme.pt.pt_map,Scheme.pt.pt_map,hq]

end
end Q474.Counter
