import Q476.GeomCoverCore
import Q476.GeomActiveComponent
import Q476.GeomIterateRank
import Q476.AlgoDynamical

/-! Return-graph certificates from the actual maps of function fields. -/

namespace Q476.GeomDynamicsCover

open Algo GeomCoverCore GeomReturnLocus GeomReturnGraph MvPolynomial
open scoped Q476.Algo.Zariski

universe u
variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

set_option maxHeartbeats 1000000 in
theorem curves (geom : a.GeometricInput) (agree : a.chartAgreement)
    (stable : a.chartStability) (localVal : GeomLocalValuation.Condition (surface a))
    (w : a.Dynamics) (k : ℕ) : Curves a k (w.sequence.δ ^ k) := by
  letI := w.field
  letI := w.algebra
  let g := GeomPossible.loci a agree stable
  letI : IrreducibleSpace g.surface := geom.irreducible
  have hirr : IsIrreducible g.surface := by
    have h := (IrreducibleSpace.isIrreducible_univ g.surface).image Subtype.val
      continuous_subtype_val.continuousOn
    simpa using h
  intro I _ _ _ eq F m hm Δ _ upper J hJ hg tr sub closed irr proper active
  letI : J.IsPrime := hJ
  let N := k * length d Δ
  let q := MvPolynomial.map (algebraMap K (Closure.F K)) F
  have hq : q.IsHomogeneous m := by
    intro i hi
    rw [show q = MvPolynomial.map (algebraMap K (Closure.F K)) F from rfl, coeff_map] at hi
    exact hm (fun hz => hi (by rw [hz,map_zero]))
  have desc := inverse_description a agree stable N F
  have infinite : (curve J ∩ GeomInverseCover.locus g N {z | eval z.val q = 0}).Infinite := by
    unfold GeomCoverAssembly.active at active
    refine active.mono ?_
    rintro x ⟨hx,⟨⟨p,s⟩,hps,hp⟩⟩
    change p = x at hp
    subst x
    exact ⟨hx, ((desc p s).mp hps).1⟩
  have degree : Module.finrank (w.pullback ^ N).fieldRange w.L =
      (w.sequence.δ ^ k) ^ length d Δ := by
    rw [GeomIterateRank.finrank_pow w.pullback w.degrees.1 N]
    exact pow_mul _ _ _
  have pos : 0 < Module.finrank (w.pullback ^ N).fieldRange w.L := by
    rw [degree]
    exact pow_pos (pow_pos (zero_lt_one.trans_le w.sequence.hδ) _) _
  obtain ⟨G,cover⟩ := GeomActiveComponent.build g localVal hirr w.pivot w.least
    w.generic w.relations w.generates w.dimension w.pullback w.chart w.member w.scale
    w.unit w.action N Δ (w.sequence.δ ^ k) pos degree.le I eq q hq upper J hg tr
    (curve J) (fun _ => Iff.rfl) sub closed irr proper infinite
  refine ⟨G, ?_⟩
  intro x y hxy hx
  obtain ⟨legal,rfl⟩ := (desc x y).mp hxy
  exact cover x ⟨hx, legal⟩

theorem graph_cover_local (geom : a.GeometricInput) (agree : a.chartAgreement)
    (stable : a.chartStability) (localVal : GeomLocalValuation.Condition (surface a))
    (w : a.Dynamics) :
    GraphCover a w.sequence.step.val (w.sequence.δ ^ w.sequence.step.val) :=
  GeomCoverCore.graph_cover a geom agree stable w.dominant _ _
    (curves a geom agree stable localVal w _)

theorem graph_cover (geom : a.GeometricInput) (agree : a.chartAgreement)
    (stable : a.chartStability) (normal : GeomAffine.Normal (surface a))
    (w : a.Dynamics) :
    GraphCover a w.sequence.step.val (w.sequence.δ ^ w.sequence.step.val) :=
  graph_cover_local a geom agree stable (GeomLocalValuation.of_normal _ normal) w

theorem possible (geom : a.GeometricInput) (agree : a.chartAgreement)
    (stable : a.chartStability) (localVal : GeomLocalValuation.Condition (surface a))
    (w : a.Dynamics) : a.ProperTarget → ∃ p, a.accept p = true :=
  a.possible_of_dynamics geom agree stable
    ⟨w,graph_cover_local a geom agree stable localVal w⟩

end Q476.GeomDynamicsCover
