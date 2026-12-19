import PositiveBigRam
import PositiveCommonOpen

open AlgebraicGeometry CategoryTheory Limits Filter Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
    {W N : SchFT ℂ} (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)

def RamifiedOpen (Y : SchFT ℂ) (E : Set Y.X) (m : ℕ) : Prop :=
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
    (boundaryIdeal E).comap μ.hom ≤ boundaryIdeal (μ.hom ⁻¹' E) ^ m

theorem cover_of_ramified (Y : SchFT ℂ) [Smooth Y.π] [IsIntegral Y.X]
    [CompactSpace Y.X] [QuasiSeparatedSpace Y.X]
    {E : Set Y.X} (h : NC Y.π E) (hb : Big (logCanonical Y.π E))
    (ho : ∃ᶠ m in atTop, RamifiedOpen (D := D) p a U Y E m) :
    CoverOnNormal (D := D) W N p a U := by
  obtain ⟨m,hr,_,hm⟩ := (ho.and_eventually (eventually_big_ram h hb)).exists
  obtain ⟨V,B,T,C,Z,q,i,f,v,w,μ,hz,hμ,_,hq,he,hi,hu,hf,ha,hv,hw,hd,hp,
    hpos,halg,hs,het,hx,hram⟩ := hr
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := quasiSeparatedSpace_of_quasiSeparated Z.π
  have hbig := hm μ.hom halg hs het hx hram
  have hsm := hs.smooth
  have hzsm : Smooth Z.π := μ.over ▸ hsm
  have H : Big (canonical Z.π) := by
    have aux (π : Z.X ⟶ Sp ℂ) [Smooth π] (e : π = Z.π) (b : Big (canonical π)) :
        Big (canonical Z.π) := by subst π; exact b
    exact aux _ μ.over hbig
  exact common_open (D := D) p a U q i hu f ha v w hpos H

#print axioms cover_of_ramified
end
end Positive

