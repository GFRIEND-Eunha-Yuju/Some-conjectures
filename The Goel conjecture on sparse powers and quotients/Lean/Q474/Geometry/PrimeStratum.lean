import Q474.Geometry.IdealDescent
import Q474.Geometry.TorusStratum
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-! A prime node has its own integral affine model. Its points over a
field are exactly the solutions of the original, possibly nonreduced,
list of equations. -/

open AlgebraicGeometry CategoryTheory

namespace Q474.Geometry

variable {R F C : Type} [CommRing R] [Field F]

theorem affine_spFn_injective [IsDomain R] :
    Function.Injective (𝟙 (Sp R) : Sp R ⟶ Sp R).spFn := by
  intro a b h
  apply Sp.raw_injective
  funext x
  apply (Sp R).toFn_injective x
  rw [(Sp.regAt_raw a x).toFn, (Sp.regAt_raw b x).toFn]
  simpa only [Scheme.Hom.spFn_apply, Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap,
    RingHom.id_apply] using h

theorem quotient_spFn_kernel (J : Ideal R) [J.IsPrime] :
    RingHom.ker (Sp.map (Ideal.Quotient.mk J)).spFn = J := by
  let j := 𝟙 (Sp (R ⧸ J))
  ext r
  have he := j.spFn_comp_map (Ideal.Quotient.mk J) r
  rw [Category.id_comp] at he
  rw [RingHom.mem_ker, he, (map_eq_zero_iff j.spFn affine_spFn_injective),
    Ideal.Quotient.eq_zero_iff_mem]

theorem prime_node_model [IsDomain R] (p : C → R) (s : List C)
    (hn : nodeRadical p s ≠ ⊥) (hp : (nodeRadical p s).IsPrime) :
    ∃ (W : Scheme.{0}) (_ : IsIntegral W) (i : W ⟶ Sp R),
      IsClosedImmersion i ∧ Set.range i ≠ Set.univ ∧
      RingHom.ker i.spFn = nodeRadical p s ∧
      ∀ (z : ℕ → R →+* F) (m : ℕ), nodeHit p z s m ↔
        ∃ w : W.pt F, i.pt w = Sp.pt (z m) := by
  let J := nodeRadical p s
  let i := Sp.map (Ideal.Quotient.mk J)
  have hj : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of R) J
  have hk : RingHom.ker i.spFn = J := quotient_spFn_kernel J
  refine ⟨Sp (R ⧸ J), inferInstance, i, hj, ?_, hk, ?_⟩
  · intro hall
    have hs : ((Sp.ideal J).support : Set (Sp R)) = Set.range i := by
      rw [← Sp.ker_mk]
      exact i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq
    let x : Sp R := ⟨⊥, Ideal.isPrime_bot⟩
    have hx : x ∈ (Sp.ideal J).support := by
      rw [← SetLike.mem_coe, hs, hall]
      trivial
    exact hn (bot_unique ((Sp.mem_support_ideal ..).mp hx))
  · intro z m
    constructor
    · intro hm
      let w := Ideal.Quotient.lift J (z m) (fun _ hr => hm.radical hr)
      refine ⟨Sp.pt w, ?_⟩
      rw [Sp.map_pt, Sp.toRingHom_pt]
      exact congrArg Sp.pt (RingHom.ext fun _ => rfl)
    · rintro ⟨w, he⟩ c hc
      have hp' : p c ∈ J := Ideal.le_radical (Ideal.subset_span ⟨c, hc, rfl⟩)
      have he' := congrArg (fun y : (Sp R).pt F => y.toRingHom (p c)) he
      dsimp only [i] at he'
      rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr hp', map_zero] at he'
      exact he'.symm

end Q474.Geometry
