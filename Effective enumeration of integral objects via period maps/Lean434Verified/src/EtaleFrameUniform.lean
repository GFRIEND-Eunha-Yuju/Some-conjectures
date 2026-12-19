import EtaleGlobal
import EtaleAut

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem Atlas.uniform_aut_card {S : Scheme.{0}} (D : Atlas S)
    [CompactSpace (pullback D.p D.p : Scheme.{0})] :
    ∃ n : ℕ, ∀ (Ω : Type) [Field Ω] (z : Spec (CommRingCat.of Ω) ⟶ D.U),
      Finite (D.AutAt z) ∧ Nat.card (D.AutAt z) ≤ n := by
  obtain ⟨n, hn⟩ := Q478.External.finite_arrow_global (pullback.lift D.s D.t D.over)
  refine ⟨n, ?_⟩
  intro Ω _ z
  apply hn Ω (pullback.lift z z (show z ≫ D.p = z ≫ D.p from rfl)) (D.AutAt z) Atlas.AutAt.arrow
    (fun _ _ h => Atlas.AutAt.ext h)
  intro r
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact r.property.1
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact r.property.2

theorem Atlas.uniform_frame_card {S : Scheme.{0}} (D : Atlas S)
    [CompactSpace (pullback D.p D.p : Scheme.{0})] [GroupoidLaws D] :
    ∃ n : ℕ, ∀ (Ω : Type) [Field Ω] (z : Spec (CommRingCat.of Ω) ⟶ D.U)
      {A : Scheme.{0}} {a : A ⟶ S} [Etale a] [Surjective a] (d : Datum D a)
      (b : Spec (CommRingCat.of Ω) ⟶ S),
      Finite {F : d.Frame b // F.anchor = z} ∧ Nat.card {F : d.Frame b // F.anchor = z} ≤ n := by
  obtain ⟨n, hn⟩ := D.uniform_aut_card
  refine ⟨n, ?_⟩
  intro Ω _ z A a _ _ d b
  obtain ⟨hf, hb⟩ := hn Ω z
  cases isEmpty_or_nonempty {F : d.Frame b // F.anchor = z} with
  | inl h => exact ⟨inferInstance, by simp⟩
  | inr h =>
    obtain ⟨⟨F, hz⟩⟩ := h
    let e : D.AutAt z ≃ {G : d.Frame b // G.anchor = z} := F.anchorFiberEquiv hz
    exact ⟨Finite.of_injective e.symm e.symm.injective, (Nat.card_congr e.symm).le.trans hb⟩

#print axioms Atlas.uniform_frame_card
end Bridge434.Cech
