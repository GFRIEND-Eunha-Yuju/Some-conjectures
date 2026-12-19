import TestFraction60Cartier
import TestFraction60Loss

/-! # Branch sections on the given first wall

All components and ideals below are on the original model, or are their
actual pullbacks. Finite avoidance does not assert Bertini transversality. -/
noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {V W : ComplexVariety} {K M D B L : WeilDivisor V.scheme}
    {P : RationalWeilDivisor V.scheme} {m : ℕ} {u : ℚ} {f g j : Frames V}
    {R A J : V.scheme.Line} {b a : V.scheme.Raw} {I N : V.scheme.IdealSheafData}
    {v : V.scheme.functionFieldˣ} {S : Set V.scheme}

/-- Keep the generic points supplied by `First.point_product`, so the
boundary and point ideal can be compared label by label. -/
theorem Cut.snc_product (h : Cut V B b I) {ι : Type} [Fintype ι]
    {T : ι → V.scheme.IdealSheafData} (snc : V.structural.SNC T)
    (ir : ∀ i, IsIrreducible ((T i).support : Set V.scheme))
    (off : ∀ E : PrimeDivisor V.scheme, (∀ i, E.1 ∉ (T i).support) → B E = 0)
    {e : ι → PrimeDivisor V.scheme} (gen : ∀ i, IsGenericPoint (e i).1 ((T i).support : Set V.scheme)) :
    I = ∏ i, T i ^ (B (e i)).toNat := by
  have mult (E : PrimeDivisor V.scheme) : ((B E).toNat : ℕ∞) = I.colength E.1 := by
    rw [← h.coeff E,Int.toNat_natCast,ENat.natCast_toNat (h.cartier.colength_lt_top E.2).ne]
  have hs : (I.support : Set V.scheme) ⊆ ⋃ i, ((T i).support : Set V.scheme) := by
    intro z hz
    obtain ⟨y,hzy,hy⟩ := exists_maximal_ge hz
    let E : PrimeDivisor V.scheme := ⟨y,h.cartier.coheight hy⟩
    have hit : ∃ i, y ∈ (T i).support := by
      by_contra! ho
      have pos : 0 < I.colength E.1 := colength_pos.mpr hy.1
      rw [← mult E,off E ho] at pos
      simp at pos
    obtain ⟨i,hi⟩ := hit
    exact mem_iUnion.mpr ⟨i,(show y ⤳ z from hzy).mem_closed (T i).support.isClosed hi⟩
  have labels := snc.cartierLabels ir
  rw [labels.eq_prod_pow_iff _ h.cartier hs]
  intro i
  have id : (e i).1 = (ir i).genericPoint :=
    (((gen i).specializes (labels.generic i).mem).antisymm
      ((labels.generic i).specializes (gen i).mem)).eq
  rw [mult,id]

/-- The geometric input of a root construction, not an assertion of
smoothness of the moving part. `I` and `N` are the actual zero ideals. -/
structure Branch (V : ComplexVariety) (B L : WeilDivisor V.scheme) (m : ℕ)
    (f : Frames V) (R : V.scheme.Line) (S : Set V.scheme) (b a : V.scheme.Raw)
    (v : V.scheme.functionFieldˣ) (I N : V.scheme.IdealSheafData) : Prop where
  fixed : Cut V B b I
  moving : Cut V (principalDivisor V.scheme v + L) a N
  reg : (R^m).Reg (b*a)
  val : ∀ z, value (f^m) (b*a) z = v.val
  avoid : ∀ z ∈ S, IsUnit (a z) ∧ z ∉ N.support
  separate : ∀ E : PrimeDivisor V.scheme, B E ≠ 0 → E.1 ∉ N.support

lemma Branch.ne_zero (h : Branch V B L m f R S b a v I N) : b*a ≠ 0 := by
  intro hz
  have e := h.val (genericPoint V.scheme)
  rw [hz] at e
  exact v.ne_zero (by simpa [value] using e.symm)

theorem Branch.total (h : Branch V B L m f R S b a v I N)
    (hc : Cleared V K M D P u m B L) :
    Cut V (m • (D-K) + principalDivisor V.scheme v) (b*a) (I*N) ∧
    ∀ E, B E ≠ 0 → (m • (D-K) + principalDivisor V.scheme v) E = B E := by
  rw [hc.integral,add_assoc,add_comm L]
  refine ⟨h.fixed.mul h.moving,fun E he ↦ ?_⟩
  rw [Finsupp.add_apply,← h.moving.coeff E,colength_eq_zero.mpr (h.separate E he)]
  simp

/-- One moving section works for any prescribed finite set and all fixed
components simultaneously; it is a section of the original moving line. -/
theorem Root.cartier_branch (r : Root V D K B L m f g j R A J)
    (h : Cleared V K M D P u m B L) (hn : V.IsNormal) (hs : S.Finite) :
    ∃ b a v I N, J.Reg b ∧ A.Reg a ∧ (∀ z, value j b z = 1) ∧ (∀ z, value g a z = v.val) ∧
      Branch V B L m f R S b a v I N := by
  obtain ⟨b,hb,one,_⟩ := r.section h hn
  obtain ⟨I,hI⟩ := r.fixed.cut hb 1 one
  have p1 : principalDivisor V.scheme 1 = 0 := by
    ext E
    have e := ord_pow V.scheme (1 : V.scheme.functionField) one_ne_zero 0 E.1
    simp only [pow_zero,Nat.cast_zero,zero_mul] at e
    rw [principalDivisor_apply,Units.val_one,e,Finsupp.zero_apply]
  rw [p1,zero_add] at hI
  obtain ⟨a,v,N,ha,val,hN,avoid⟩ := r.moving.avoid r.gg
    (hs.union (B.support.finite_toSet.image Subtype.val))
  refine ⟨b,a,v,I,N,hb,ha,one,val,hI,hN,?_,?_,fun z hz ↦ avoid z (Or.inl hz),?_⟩
  · rw [r.power]; exact hb.mul ha
  · intro z; rw [r.frames,value_mul,one,val,one_mul]
  · intro E he
    exact (avoid E.1 (Or.inr ⟨E,Finsupp.mem_support_iff.mpr he,rfl⟩)).2

/-- The section, ideals and avoidance are all transported, not reselected. -/
theorem Branch.cover (h : Branch V B L m f R S b a v I N) (hn : V.IsNormal) (hw : W.IsNormal)
    (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    Branch W (lift p B) (lift p L) m (pullFrames p f) (p.lineMap R) (p ⁻¹' S)
      (p.rawMap b) (p.rawMap a) (Units.map (functionFieldPullback p).toMonoidHom v)
      (I.comap p) (N.comap p) := by
  have := dominant p
  let w := Units.map (functionFieldPullback p).toMonoidHom v
  have ed : lift p (principalDivisor V.scheme v + L) = principalDivisor W.scheme w + lift p L := by
    ext F
    simp only [lift_apply,Finsupp.add_apply,principalDivisor_apply]
    rw [show w.val = functionFieldPullback p v.val from rfl,ord_etale hn hw p F _ v.ne_zero]
    rfl
  have mov := h.moving.cover (W := W) p
  rw [ed] at mov
  refine ⟨h.fixed.cover p,mov,?_,?_,?_,?_⟩
  · rw [← map_pow,← map_mul]; exact h.reg.pull p
  · intro z
    have pw : (pullFrames (W := W) p f)^m = pullFrames p (f^m) := by
      funext y; simp only [Pi.pow_apply,pullFrames,map_pow]
    rw [pw,← map_mul,value_pull,h.val]; rfl
  · intro z hz
    have hu := (p.isUnit_rawMap a z).mpr (h.avoid (p z) hz).1
    exact ⟨hu,mov.off hu⟩
  · intro F he
    rw [support_comap]
    exact h.separate (down p F) he

variable {ι : Type} [Fintype ι] {T : ι → V.scheme.IdealSheafData} {e : ι → PrimeDivisor V.scheme}

/-- In particular, the pullback uses the original exponents even when a
label splits. No irreducibility hypothesis is needed upstairs. -/
theorem Branch.cover_product
    (h : Branch V B L m f R S b a v (∏ i, T i ^ (B (e i)).toNat) N)
    (hn : V.IsNormal) (hw : W.IsNormal) (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    Branch W (lift p B) (lift p L) m (pullFrames p f) (p.lineMap R) (p ⁻¹' S)
      (p.rawMap b) (p.rawMap a) (Units.map (functionFieldPullback p).toMonoidHom v)
      (∏ i, (T i).comap p ^ (B (e i)).toNat) (N.comap p) := by
  have up := h.cover hn hw p
  simp only [comap_prod,comap_pow] at up
  exact up

/-- Keep all the original labels, including coefficient-zero labels, out of
this moving divisor at their generic points. The fixed ideal is a product,
not just an equality of classes. -/
theorem Root.labelled_branch (r : Root V D K B L m f g j R A J)
    (h : Cleared V K M D P u m B L) (hn : V.IsNormal) (hs : S.Finite)
    (snc : V.structural.SNC T) (ir : ∀ i, IsIrreducible ((T i).support : Set V.scheme))
    (off : ∀ E : PrimeDivisor V.scheme, (∀ i, E.1 ∉ (T i).support) →
      (rationalize V.scheme K - P) E = 0 ∧ M E = 0)
    (gen : ∀ i, IsGenericPoint (e i).1 ((T i).support : Set V.scheme)) :
    ∃ b a v N, J.Reg b ∧ A.Reg a ∧ (∀ i, (B (e i)).toNat < m) ∧
      Branch V B L m f R (S ∪ Set.range (fun i ↦ (e i).1)) b a v (∏ i, T i ^ (B (e i)).toNat) N := by
  obtain ⟨b,a,v,I,N,hb,ha,_,_,br⟩ := r.cartier_branch h hn
    (hs.union (Set.finite_range fun i ↦ (e i).1))
  have eq := br.fixed.snc_product snc ir (fun E ho ↦ (h.off E (off E ho)).2) gen
  rw [eq] at br
  exact ⟨b,a,v,N,hb,ha,fun i ↦ by have := h.bounds (e i); omega,br⟩

/-- The same first wall gives both adjoint systems with one canonical line,
one point ideal decomposition and one denominator. The two moving divisors
can moreover be chosen with no common prime component. -/
theorem First.branch_pair {X : ComplexVariety} [IsAffine X.scheme]
    {hX : X.IsNormal} {Y : BirationalModel X} {x : X.scheme} {hx : IsClosed ({x} : Set X.scheme)}
    {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    {hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)}
    {KY M Bt Lt Bc Lc : WeilDivisor Y.variety.scheme} {t c : ℚ}
    {n : ℕ} {T : Fin n → Y.variety.scheme.IdealSheafData}
    (h : First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc)
    {S : Set Y.variety.scheme} (hs : S.Finite) :
    let V := Y.variety
    let A := discrepancy hX K hQ Y KY
    let D := rounded A M t
    let C := rounded A M c
    let m := common hQ t c
    ∃ e : Fin n → PrimeDivisor V.scheme, Function.Injective e ∧
      (∀ i, IsGenericPoint (e i).1 ((T i).support : Set V.scheme)) ∧
      (pointIdeal x hx).comap Y.morphism = ∏ i, T i ^ (M (e i)).toNat ∧
      (∀ i, (Bt (e i)).toNat < m ∧ (Bc (e i)).toNat < m) ∧
      let U := S ∪ Set.range (fun i ↦ (e i).1)
      ∃ k H ft gt jt Rt At Jt fc gc jc Rc Ac Jc bt at' vt Nt bc ac vc Nc,
        Models V KY k H ∧ Root V D KY Bt Lt m ft gt jt Rt At Jt ∧
        Root V C KY Bc Lc m fc gc jc Rc Ac Jc ∧
        Models V D (k*ft) (H*Rt) ∧ Models V C (k*fc) (H*Rc) ∧
        Jt.Reg bt ∧ At.Reg at' ∧ Jc.Reg bc ∧ Ac.Reg ac ∧
        Branch V Bt Lt m ft Rt U bt at' vt (∏ i, T i ^ (Bt (e i)).toNat) Nt ∧
        Branch V Bc Lc m fc Rc U bc ac vc (∏ i, T i ^ (Bc (e i)).toNat) Nc ∧
        ∀ E, (principalDivisor V.scheme vt + Lt) E ≠ 0 → (principalDivisor V.scheme vc + Lc) E = 0 := by
  intro V A D C m
  have := h.snc.smooth
  obtain ⟨e,inj,gen,point⟩ := h.point_product
  obtain ⟨k,hk⟩ := charts_of_equations (smooth_equation Y.variety KY)
  obtain ⟨H,model⟩ := hk.model Y.normal
  obtain ⟨ft,gt,jt,Rt,At,Jt,rt⟩ := h.pair.left.root Y.normal
  obtain ⟨fc,gc,jc,Rc,Ac,Jc,rc⟩ := h.pair.right.root Y.normal
  obtain ⟨bt,at',vt,Nt,hbt,hat,lt,brt⟩ := rt.labelled_branch h.pair.left Y.normal hs
    h.snc h.ir h.off gen
  let G := principalDivisor V.scheme vt + Lt
  obtain ⟨bc,ac,vc,Nc,hbc,hac,lc,brc⟩ := rc.labelled_branch h.pair.right Y.normal
    (hs.union (G.support.finite_toSet.image Subtype.val)) h.snc h.ir h.off gen
  refine ⟨e,inj,gen,point,fun i ↦ ⟨lt i,lc i⟩,k,H,ft,gt,jt,Rt,At,Jt,fc,gc,jc,Rc,Ac,Jc,
    bt,at',vt,Nt,bc,ac,vc,Nc,model,rt,rc,rt.adjoint Y.normal model,rc.adjoint Y.normal model,
    hbt,hat,hbc,hac,brt,?_,?_⟩
  · exact ⟨brc.fixed,brc.moving,brc.reg,brc.val,fun z hz ↦
      brc.avoid z (hz.imp_left Or.inl),brc.separate⟩
  · intro E he
    have ho := (brc.avoid E.1 (Or.inl (Or.inr ⟨E,Finsupp.mem_support_iff.mpr he,rfl⟩))).2
    rw [← brc.moving.coeff E,colength_eq_zero.mpr ho]
    simp

#print axioms Cut.snc_product
#print axioms Branch.ne_zero
#print axioms Branch.total
#print axioms Root.cartier_branch
#print axioms Branch.cover
#print axioms Branch.cover_product
#print axioms Root.labelled_branch
#print axioms First.branch_pair
end Q478.Fraction60
