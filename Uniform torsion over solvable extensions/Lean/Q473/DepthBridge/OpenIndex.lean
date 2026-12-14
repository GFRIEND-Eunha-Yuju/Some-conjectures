import Mathlib

/-! Taking the closure inside the acting subgroup preserves the invariant
set and replaces a positive relative index by a divisor of it. -/

namespace Q473.DepthBridge

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [SMul G X]

/-- The closure is taken in H, so no closedness assumption on H is required. -/
theorem exists_open_stabilizer_of_dvd
    (hcont : ∀ x : X, Continuous (fun g : G => g • x))
    (H U : Subgroup G) (hle : U ≤ H) (hpos : 0 < U.relIndex H)
    (S : Set X) (hS : IsClosed S) (hstab : ∀ g ∈ U, Set.MapsTo (g • ·) S S) :
    ∃ V : Subgroup G, U ≤ V ∧ V ≤ H ∧ V.relIndex H ∣ U.relIndex H ∧
      IsOpen ((V.comap H.subtype : Subgroup H) : Set H) ∧
      ∀ g ∈ V, Set.MapsTo (g • ·) S S := by
  let W : Subgroup H := U.comap H.subtype
  let V := W.topologicalClosure.map H.subtype
  have hV : V.comap H.subtype = W.topologicalClosure := by
    ext g
    constructor
    · rintro ⟨x, hx, he⟩
      exact H.subtype_injective he ▸ hx
    · intro hg
      exact ⟨g, hg, rfl⟩
  letI : W.FiniteIndex := ⟨hpos.ne'⟩
  letI : W.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le W.le_topologicalClosure
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact ⟨⟨g, hle hg⟩, W.le_topologicalClosure (show (⟨g, hle hg⟩ : H) ∈ W from hg), rfl⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · change (V.comap H.subtype).index ∣ W.index
    rw [hV]
    exact Subgroup.index_dvd_of_le W.le_topologicalClosure
  · rw [hV]
    exact W.topologicalClosure.isOpen_of_isClosed_of_finiteIndex W.isClosed_topologicalClosure
  · rintro _ ⟨g, hg, rfl⟩ x hx
    have hc : IsClosed {a : H | (a : G) • x ∈ S} :=
      hS.preimage ((hcont x).comp continuous_subtype_val)
    exact closure_minimal (s := (W : Set H)) (fun a ha => hstab (a : G) ha hx) hc hg

/-- An open subgroup of no greater relative index still preserves the closed set. -/
theorem exists_open_stabilizer
    (hcont : ∀ x : X, Continuous (fun g : G => g • x))
    (H U : Subgroup G) (hle : U ≤ H) (hpos : 0 < U.relIndex H)
    (S : Set X) (hS : IsClosed S) (hstab : ∀ g ∈ U, Set.MapsTo (g • ·) S S) :
    ∃ V : Subgroup G, V ≤ H ∧ 0 < V.relIndex H ∧ V.relIndex H ≤ U.relIndex H ∧
      IsOpen ((V.comap H.subtype : Subgroup H) : Set H) ∧
      ∀ g ∈ V, Set.MapsTo (g • ·) S S := by
  obtain ⟨V, _, hVH, hdvd, hopen, hstable⟩ :=
    exists_open_stabilizer_of_dvd hcont H U hle hpos S hS hstab
  exact ⟨V, hVH, Nat.pos_of_dvd_of_pos hdvd hpos, Nat.le_of_dvd hpos hdvd, hopen, hstable⟩

end Q473.DepthBridge
