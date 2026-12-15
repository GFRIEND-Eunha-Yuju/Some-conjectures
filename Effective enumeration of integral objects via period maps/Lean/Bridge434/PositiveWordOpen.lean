import PositiveWordRam
import PositiveRamifiedOpen
import PositiveBigRam
import PositiveCommonOpen

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Cover
namespace Positive
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
    {W N : SchFT ℂ} (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)

variable {L G : Type} [Group G] {k : L → ℕ}
def WordOpen (Y : SchFT ℂ) (E : Set Y.X) (T₀ : (c : L) → Fin (k c) → G) (Q : FiniteImage G) : Prop :=
  ∃ (V B T C Z : SchFT ℂ) (q : V ⟶ N) (i : B ⟶ V) (f : B ⟶ T)
    (v : C ⟶ T) (w : C ⟶ Z) (μ : Z ⟶ Y)
    (_ : IsIntegral Z.X) (_ : IsDominant μ.hom) (_ : IsIntegral Y.X),
    IsFinite q.hom ∧ Etale q.hom ∧ IsOpenImmersion i.hom ∧
    Set.range (i ≫ q ≫ p).hom ⊆ Set.range U.ι ∧ Surjective f.hom ∧
    HasAction D ((i ≫ q ≫ p).hom ≫ a) f.hom ∧
    IsOpenImmersion v.hom ∧ IsOpenImmersion w.hom ∧ IsDominant w.hom ∧
    IsProjective Z.π ∧ 0 < topologicalKrullDim Z.X ∧
    (letI := μ.hom.mapFn.toAlgebra; Algebra.IsAlgebraic Y.X.Fn Z.X.Fn) ∧
    SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' E) ∧ (∃ x, μ.hom.EtaleAt x) ∧ (∃ x, μ.hom x ∉ E) ∧
    FixedBoundary T₀ Q μ.hom Y.π E

theorem ramified_of_word (Y : SchFT ℂ) {E : Set Y.X} (h : NC Y.π E)
    {T₀ : (c : L) → Fin (k c) → G} {Q : FiniteImage G} {m : ℕ}
    (sep : SeparatesShortWords T₀ m Q) (ho : WordOpen (D := D) p a U Y E T₀ Q) :
    RamifiedOpen (D := D) p a U Y E m := by
  obtain ⟨V,B,T,C,Z,q,i,f,v,w,μ,hz,hμ,hy,hq,he,hi,hu,hf,ha,hv,hw,hd,hp,
    hpos,halg,hs,het,hx,hram⟩ := ho
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  exact ⟨V,B,T,C,Z,q,i,f,v,w,μ,hz,hμ,hy,hq,he,hi,hu,hf,ha,hv,hw,hd,hp,
    hpos,halg,hs,het,hx,ideal_of_fixed sep μ.hom h hs hram⟩

theorem cover_of_word [Fintype L] {I A : Type} {J : I → Type} {K n : Type}
    [Field K] [Fintype n] [DecidableEq n] [Finite I] [∀ i, Finite (J i)] [Finite A]
    (Y : SchFT ℂ) [Smooth Y.π] [IsIntegral Y.X]
    {E : Set Y.X} (h : NC Y.π E) (hb : Big (logCanonical Y.π E))
    (gen : ∀ i : I, J i → (Matrix n n K)ˣ) (arrow : A → (Matrix n n K)ˣ)
    (T₀ : (c : L) → Fin (k c) → transportSubgroup gen arrow)
    (ho : ∀ Q, WordOpen (D := D) p a U Y E T₀ Q) :
    CoverOnNormal (D := D) W N p a U := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  apply cover_of_ramified (D := D) p a U Y h hb
  apply Filter.Eventually.frequently
  filter_upwards with m
  obtain ⟨Q,hQ⟩ := transport_depth gen arrow T₀ m
  exact ramified_of_word (D := D) p a U Y h hQ (ho Q)

#print axioms cover_of_word
end
end Positive
