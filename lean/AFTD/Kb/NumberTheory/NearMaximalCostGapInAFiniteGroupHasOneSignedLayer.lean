import AFTD.Prelude
import AFTD.Kb.NumberTheory.PositiveCostQuotientSubatom
import AFTD.Kb.NumberTheory.ThreeQuarterGroupAtomHasFrequentGenerator
import AFTD.Kb.NumberTheory.SignedGapSuppliesFrequentGeneratorAndMaximalPoint
import AFTD.Kb.NumberTheory.GroupAtomHasOneLayerInFrequentGeneratorCoordinates
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# near_maximal_cost_gap_in_a_finite_group_has_one_signed_layer

Topic: elementary_number_theory   Node: f0fcb302d882

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Signed residue step for two dominant sites with opposite first coordinates. Work in their lattice quotient with cost given by negative signed area minus twice their determinant.

Let a multiset of tags have phases in a finite abelian group of order D and integer costs from −1.0001 M to M for a positive integer M. Suppose its phase sum is zero and total cost at least 0.9999 D M. Every zero-phase submultiset with positive cost must have at least the full cost. Then a tag p present in the multiset has a generating phase and cost at least 0.99 M. There are integer coordinates z for the tags with z(p)=1 and total D. Each tag v present has z(v)≥−1, phase equal to z(v) times the phase of p, and cost at most z(v) times the cost of p.
-/

open scoped BigOperators
namespace BoxLayer
open Multiset
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {α G : Type*} [AddCommGroup G] [Fintype G]
private def val (c : α → ℤ) (U : Multiset α) : ℤ:=(U.map c).sum
private theorem plus (c : α → ℤ) (U V : Multiset α) :
    val c (U+V)=val c U+val c V:=by simp [val]
private theorem ins (c : α → ℤ) (p : α) (U : Multiset α) :
    val c (p ::ₘ U)=c p+val c U:=by simp [val]
private theorem single (c : α → ℤ) (p : α) : val c {p}=c p:=by simp [val]

private theorem start [DecidableEq α] [DecidableEq G] (O : Multiset α)
    (phase : α → G) (c : α → ℤ) (M : ℤ) (mp : 0<M)
    (cap : ∀ v∈O, -10001*M ≤ 10000*c v ∧ c v≤M)
    (zero : (O.map phase).sum=0)
    (large : 9999*(Fintype.card G:ℤ)*M ≤ 10000*val c O)
    (gap : ∀ U≤O,(U.map phase).sum=0 → 0<val c U → val c O≤val c U) :
    ∃ p∈O,addOrderOf (phase p)=Fintype.card G ∧ 99*M≤100*c p ∧
      (∀ v∈O,phase v=phase p → c v≤c p) ∧
      ∃ U≤O,(U.map phase).sum=0 ∧ 9999*(Fintype.card G:ℤ)*M≤10000*val c U ∧
       (∀ V<U.map phase,V.sum=0 → V=0) ∧ 3*Fintype.card G≤4*U.card ∧
       Fintype.card G≤2*(U.map phase).count (phase p):=by
  let D:ℤ:=Fintype.card G
  have dp : 0<D:=by dsimp [D];exact_mod_cast Fintype.card_pos
  let k:=10000*D
  let w:=fun v=>k*c v
  let L:=9999*D*M
  let B:=k*M
  have kp : 0<k:=by dsimp [k];positivity
  have bound (U : Multiset α) (uo : U≤O) : val c U≤(U.card:ℤ)*M:=by
    have h:=sum_le_card_nsmul (U.map c) M (by
      intro t ht;obtain ⟨v,hv,rfl⟩:=mem_map.mp ht;exact (cap v (mem_of_le uo hv)).2)
    simpa [val,nsmul_eq_mul] using h
  have scale (U : Multiset α) : (U.map w).sum=k*val c U:=by
    induction U using Multiset.induction_on with
    | empty => simp [val]
    | @cons v U ih => rw [map_cons,sum_cons,ih,ins,mul_add]
  have rich (U) : D*L≤(U.map w).sum ↔ 9999*D*M≤10000*val c U:=by
    rw [scale,show k=10000*D from rfl,show L=9999*D*M from rfl]
    rw [show 10000*D*val c U=D*(10000*val c U) by ring]
    exact mul_le_mul_iff_right₀ dp
  have pos : 0<val c O:=by exact lt_of_mul_lt_mul_left (lt_of_lt_of_le
    (by rw [mul_zero]; change (0:ℤ)<9999*D*M;positivity : (10000:ℤ)*0<9999*(Fintype.card G:ℤ)*M) large) (by norm_num)
  obtain ⟨U,uo,uz,price,free,len,p,hp,ord,big,best,freq⟩:=
    signed_gap_supplies_frequent_generator_and_maximal_point O phase w L B
      (by dsimp [B,k,L];nlinarith only [mul_pos dp mp])
      (by change 2*D≤10000*D*M;nlinarith only [dp,mul_nonneg dp.le (show 0≤M-1 by omega)])
      (fun v hv=>mul_le_mul_of_nonneg_left (cap v hv).2 kp.le)
      zero (by rw [scale];exact mul_pos kp pos) (by
        intro U uo h d n
        have q:=(rich U).mp h
        have r:=bound U uo
        dsimp [D] at q;rw [d] at q;rw [n] at r
        norm_num at q r;omega)
      (by
        intro V vo z cp
        rw [scale] at cp
        have x:=gap V vo z (pos_of_mul_pos_right cp kp.le)
        exact (rich V).mpr (large.trans (mul_le_mul_of_nonneg_left x (by norm_num))))
  have hi : 99*M≤100*c p:=by
    have e : 9999*D*M≤10000*D*c p:=big
    apply le_of_mul_le_mul_left _ dp
    linarith only [e,mul_pos dp mp]
  exact ⟨p,hp,ord,hi,fun v hv eq=>le_of_mul_le_mul_left (best v hv eq) kp,
    U,uo,uz,(rich U).mp price,free,len,freq⟩
private theorem finite_group_full_order_has_least_representatives {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : G) (ord : addOrderOf g=Fintype.card G) : ∀ z : G,∃ k : ℕ,k < Fintype.card G ∧ z=k • g := by
  have top : AddSubgroup.zmultiples g=⊤ := (AddSubgroup.card_eq_iff_eq_top (AddSubgroup.zmultiples g)).mp
    (by rw [Nat.card_zmultiples,ord,Nat.card_eq_fintype_card])
  intro z
  have mem : z ∈ AddSubgroup.zmultiples g := top ▸ AddSubgroup.mem_top _
  have img := (isOfFinAddOrder_of_finite g).mem_zmultiples_iff_mem_range_addOrderOf.mp mem
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp img
  exact ⟨k,ord ▸ Finset.mem_range.mp hk,eq.symm⟩

private theorem coordinates [DecidableEq G] (O : Multiset α)
    (phase : α → G) (c : α → ℤ) (p : α) (hp : p∈O)
    (D : ℕ) (defD : D=Fintype.card G) (dp : 0<D)
    (M : ℤ) (mp : 0<M) (ord : addOrderOf (phase p)=D) (hc : 99*M≤100*c p)
    (best : ∀ v∈O,phase v=phase p → c v≤c p)
    (cap : ∀ v∈O, -10001*M ≤ 10000*c v ∧ c v≤M) :
    ∃ z : α → ℤ,z p=1 ∧ ∀ v∈O,-1≤z v ∧ z v≤D ∧
     phase v=z v • phase p ∧ c v≤z v*c p ∧ (z v-D)*c p<c v:=by
  have pos : 0<c p:=by omega
  have d : 0<(D:ℤ):=by omega
  have dz : (D:ℤ) • phase p=0:=by rw [natCast_zsmul,←ord];exact addOrderOf_nsmul_eq_zero _
  have ex (v : α) : ∃ j : ℤ,phase v=j • phase p ∧ c v≤j*c p ∧ (j-D)*c p<c v:=by
    obtain ⟨n,_,e⟩:=finite_group_full_order_has_least_representatives (phase p) (ord.trans defD) (phase v)
    let a:ℤ:=(n:ℤ)*c p-c v
    let k:=a/((D:ℤ)*c p)
    have eq : a % ((D:ℤ)*c p)+D*c p*k=a:=Int.emod_add_mul_ediv ..
    have lo:=Int.emod_nonneg a (mul_pos d pos).ne'
    have hi:=Int.emod_lt_of_pos a (mul_pos d pos)
    refine ⟨(n:ℤ)-k*D,?_,?_,?_⟩
    · rw [sub_smul,mul_smul,dz,smul_zero,sub_zero,natCast_zsmul];exact e
    · dsimp only [a] at eq lo;linarith only [eq,lo]
    · dsimp only [a] at eq hi;linarith only [eq,hi]
  choose z spec using ex
  have upper (v) (hv : v∈O) : z v≤D:=by
    by_contra! bad
    have e:=spec v
    have b:=cap v hv
    have k : z v=(D:ℤ)+1:=by
      by_contra n
      have l:=mul_le_mul_of_nonneg_right (show 2≤z v-D by omega) pos.le
      linarith only [e.2.2,l,hc,b.2,mp]
    have g : phase v=phase p:=by rw [e.1,k,add_smul,dz,zero_add,one_smul]
    have r:=best v hv g
    have h:=e.2.2;rw [k,add_sub_cancel_left,one_mul] at h;omega
  have zp : z p=1:=by
    have lb : 1≤z p:=le_of_mul_le_mul_right (by rw [one_mul];exact (spec p).2.1) pos
    have x : (z p-1) • phase p=0:=by rw [sub_smul,one_smul,←(spec p).1,sub_self]
    have y : (z p-1).toNat • phase p=0:=by rw [←natCast_zsmul,Int.toNat_of_nonneg (by omega)];exact x
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr y
    rw [ord] at dvd
    have l:=upper p hp
    by_contra n
    have:=Nat.le_of_dvd (by omega) dvd;omega
  refine ⟨z,zp,fun v hv=>⟨?_,upper v hv,spec v⟩⟩
  by_contra! bad
  have h:=mul_le_mul_of_nonneg_right (show z v≤ -2 by omega) pos.le
  linarith only [(cap v hv).1,(spec v).2.1,h,hc,mp]

private theorem val_phase (O : Multiset α) (phase : α → G) (g : G) (z : α → ℤ)
    (spec : ∀ v∈O,phase v=z v • g) :
    (O.map phase).sum=val z O • g:=by
  induction O using Multiset.induction_on with
  | empty => simp [val]
  | @cons v V ih =>
    rw [map_cons,sum_cons,ins,add_smul,spec v (mem_cons_self ..),ih (fun x hx=>spec x (mem_cons_of_mem hx))]

private theorem seed [DecidableEq G] (O : Multiset α) (phase : α → G) (c z : α → ℤ)
    (p : α) (hp : p∈O) (D : ℕ) (defD : D=Fintype.card G) (dp : 0<D) (M : ℤ) (mp : 0<M)
    (ord : addOrderOf (phase p)=D) (hc : 99*M≤100*c p)
    (cap : ∀ v∈O, -10001*M ≤ 10000*c v ∧ c v≤M)
    (zp : z p=1) (spec : ∀ v∈O,-1≤z v ∧ z v≤D ∧
     phase v=z v • phase p ∧ c v≤z v*c p ∧ (z v-D)*c p<c v)
    (U : Multiset α) (uo : U≤O) (zero : (U.map phase).sum=0)
    (price : 9999*(D:ℤ)*M≤10000*val c U)
    (free : ∀ V<U.map phase,V.sum=0 → V=0) (len : 3*D≤4*U.card)
    (many : D≤2*(U.map phase).count (phase p)) :
    ∃ S≤O,val z S=D ∧ 0<val c S:=by
  have pos : 0<c p:=by omega
  by_cases d1 : D=1
  · exact ⟨{p},singleton_le.mpr hp,by rw [single,zp,d1,Nat.cast_one],by rw [single];exact pos⟩
  have more : 1<U.card:=by omega
  have each (v) (hv : v∈U) : 0<z v ∧ z v<D:=by
    obtain ⟨lo,hi,ph,u,_⟩:=spec v (mem_of_le uo hv)
    have nz : phase v≠0:=by
      intro e
      have less : ({phase v}:Multiset G)<U.map phase:=lt_of_le_of_ne
        (singleton_le.mpr (mem_map.mpr ⟨v,hv,rfl⟩))
        (by intro h;have:=congrArg card h;rw [card_singleton,card_map] at this;omega)
      exact singleton_ne_zero _ (free _ less (by simp [e]))
    have nd : z v≠D:=by
      intro h;apply nz;rw [ph,h,natCast_zsmul,←ord];exact addOrderOf_nsmul_eq_zero _
    have ne : z v≠0:=by intro e;exact nz (by rw [ph,e,zero_smul])
    have n : z v≠ -1:=by
      intro e
      rw [e,neg_one_zsmul] at ph
      rw [e,neg_one_mul] at u
      obtain ⟨R,eq⟩:=exists_cons_of_mem hv
      have zpos : 0<val c U:=by nlinarith only [price,show 0<(D:ℤ)*M by positivity]
      have few : 2<U.card:=by
        have h:=sum_le_card_nsmul (R.map c) M (by
          intro x hx;obtain ⟨a,ha,rfl⟩:=mem_map.mp hx
          exact (cap _ (mem_of_le uo (by rw [eq];exact mem_cons_of_mem ha))).2)
        rw [card_map,nsmul_eq_mul] at h
        change val c R≤_ at h
        by_contra! ht
        rw [eq,ins] at price;rw [eq,card_cons] at ht
        have b:=mul_le_mul_of_nonneg_right (show (R.card:ℤ)≤1 by omega) mp.le
        have l:=mul_le_mul_of_nonneg_right (show 2≤(D:ℤ) by omega) mp.le
        linarith only [price,h,b,l,u,pos,mp]
      have l : phase p ∈ R.map phase:=by
        by_contra not
        have count : (U.map phase).count (phase p)≤1:=by
          rw [eq,map_cons,count_cons,count_eq_zero_of_notMem not];split <;> omega
        have small : D≤2:=by omega
        obtain ⟨_,_,b,_⟩:=three_quarter_group_atom_has_frequent_generator (U.map phase) free (by rw [←defD,card_map];omega)
        rw [card_map,←defD] at b;omega
      have less : ({phase v,phase p}:Multiset G)<U.map phase:=by
        rw [eq,map_cons]
        exact Multiset.cons_lt_cons _ (lt_of_le_of_ne (singleton_le.mpr l) (by
          intro x;have:=congrArg card x
          rw [card_singleton,card_map] at this;rw [eq,card_cons] at few;omega))
      have := free _ less (by simp [ph])
      simp at this
    omega
  let t:=fun v=>(z v).toNat
  let V:=U.map t
  have eq : V.map (fun k=>k • phase p)=U.map phase:=by
    dsimp only [V]
    rw [Multiset.map_map];apply Multiset.map_congr rfl
    intro v hv
    change (z v).toNat • phase p=phase v
    rw [←natCast_zsmul,Int.toNat_of_nonneg (each v hv).1.le]
    exact (spec v (mem_of_le uo hv)).2.2.1.symm
  have posV (k) (hk : k∈V) : 0<k ∧ k<D:=by
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hk
    have:=each v hv;dsimp [t];omega
  have sum:=group_atom_has_one_layer_in_frequent_generator_coordinates (phase p) D dp ord V posV
    (by rwa [eq]) (by rw [eq];exact free) (by rwa [eq])
  have zz : (V.sum:ℤ)=val z U:=by
    rw [Nat.cast_multiset_sum]
    dsimp only [V];rw [Multiset.map_map]
    congr 1;apply Multiset.map_congr rfl
    intro v hv;exact Int.toNat_of_nonneg (each v hv).1.le
  rw [sum] at zz
  exact ⟨U,uo,zz.symm,by nlinarith only [price,show 0<(D:ℤ)*M by positivity]⟩
end BoxLayer

open scoped BigOperators
namespace BoxLayer
open Multiset
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {α : Type*}

private theorem supply (U : Multiset α) (c z : α → ℤ) (D H M : ℤ)
    (dp : 0<D) (mp : 0<M) (hc : 99*M≤100*H)
    (spec : ∀ v∈U, -1≤z v ∧ c v≤z v*H ∧ c v≤M)
    (full : val z U=D) (big : 9999*D*M≤10000*val c U)
    (k : ℤ) (kp : 0≤k) (small : 2*k≤D) :
    ∃ R≤U,val z R=k ∧ 9*k*M≤10*val c R ∧ val c R≤k*M:=by
  let hot:=fun v=>z v=1 ∧ 9*M≤10*c v
  have count (S : Multiset α) (su : S≤U) :
      10*val c S≤9*val z S*M+((S.filter hot).card:ℤ)*M:=by
    induction S using Multiset.induction_on with
    | empty => simp [val]
    | @cons v S ih =>
      have h:=ih ((le_cons_self ..).trans su)
      obtain ⟨lo,u,b⟩:=spec v (mem_of_le su (mem_cons_self ..))
      by_cases l : hot v
      · rw [ins,ins,filter_cons_of_pos _ l,card_cons,Nat.cast_add,Nat.cast_one,l.1]
        linarith only [b,h]
      rw [ins,ins,filter_cons_of_neg _ l]
      have bound : 10*c v≤9*z v*M:=by
        rcases lt_trichotomy (z v) 0 with neg|eq|pos
        · rw [show z v= -1 by omega] at u ⊢;linarith
        · rw [eq] at u ⊢;linarith
        by_cases e : z v=1
        · have p : 10*c v<9*M:=lt_of_not_ge (fun q=>l ⟨e,q⟩)
          rw [e];linarith
        have:=mul_le_mul_of_nonneg_right (show 2≤z v by omega) mp.le
        linarith
      linarith only [bound,h]
  have many : k.toNat≤(U.filter hot).card:=by
    have h:=count U le_rfl;rw [full] at h
    have b : k≤((U.filter hot).card:ℤ):=by
      apply le_of_mul_le_mul_right _ mp
      linarith only [mul_le_mul_of_nonneg_right small mp.le,mul_pos dp mp,big,h]
    omega
  have ex : 0<((U.filter hot).powersetCard k.toNat).card:=by
    rw [card_powersetCard];exact Nat.choose_pos many
  obtain ⟨R,hr⟩:=card_pos_iff_exists_mem.mp ex
  obtain ⟨rg,cr⟩:=mem_powersetCard.mp hr
  have good (V : Multiset α) (vg : V≤U.filter hot) :
      val z V=(V.card:ℤ) ∧ 9*(V.card:ℤ)*M≤10*val c V ∧ val c V≤(V.card:ℤ)*M:=by
    induction V using Multiset.induction_on with
    | empty => simp [val]
    | @cons v V ih =>
      have h:=ih ((le_cons_self ..).trans vg)
      obtain ⟨vu,eq,l⟩:=mem_filter.mp (mem_of_le vg (mem_cons_self ..))
      rw [ins,ins,eq,card_cons,Nat.cast_add,Nat.cast_one,h.1]
      have:=spec v vu
      refine ⟨by ring,by linarith only [h.2.1,l],by linarith only [h.2.2,this.2.2]⟩
  have r:=good R rg;rw [cr,Int.toNat_of_nonneg kp] at r
  exact ⟨R,rg.trans (filter_le ..),r⟩

private theorem optimal (O : Multiset α) (c z : α → ℤ) (D : ℤ)
    (seed : ∃ S≤O,val z S=D ∧ 0<val c S) :
    ∃ U V,O=U+V ∧ val z U=D ∧ 0<val c U ∧
    (∀ T≤V,T≠0 → val z T=0 → 0<val c U+val c T → 0<val c T) ∧
    (∀ R≤U,∀ T≤V,val z R=val z T → val c R<val c U+val c T → val c R≤val c T):=by
  classical
  let F:=O.powerset.toFinset.filter (fun S=>val z S=D ∧ 0<val c S)
  have mem (S) : S∈F ↔ S≤O ∧ val z S=D ∧ 0<val c S:=by simp [F]
  obtain ⟨A,ao,op⟩:=seed
  obtain ⟨B,b,low⟩:=F.exists_min_image (val c) ⟨A,(mem A).mpr ⟨ao,op⟩⟩
  let G:=F.filter (fun S=>val c S=val c B)
  obtain ⟨U,u,high⟩:=G.exists_max_image Multiset.card ⟨B,Finset.mem_filter.mpr ⟨b,rfl⟩⟩
  obtain ⟨uf,ue⟩:=Finset.mem_filter.mp u
  obtain ⟨uo,uz,cp⟩:=(mem _).mp uf
  obtain ⟨V,eq⟩:=Multiset.le_iff_exists_add.mp uo
  refine ⟨U,V,eq,uz,cp,?_,?_⟩
  · intro T tv tn tz tcp
    have f : U+T∈F:=(mem _).mpr ⟨by rw [eq];exact add_le_add le_rfl tv,
      by rw [plus,uz,tz,add_zero],by rw [plus];exact tcp⟩
    have g:=low _ f;rw [plus,←ue] at g
    by_contra! neg
    have h:=high (U+T) (Finset.mem_filter.mpr ⟨f,by rw [plus];omega⟩)
    rw [card_add] at h
    have:=card_pos.mpr tn;omega
  · intro R ru T tv same short
    obtain ⟨W,w⟩:=Multiset.le_iff_exists_add.mp ru
    rw [w,plus] at uz short
    have f : W+T∈F:=(mem _).mpr ⟨by rw [eq,w];exact add_le_add (Multiset.le_add_left ..) tv,
      by rw [plus];omega,by rw [plus];omega⟩
    have h:=low _ f;rw [plus,←ue,w,plus] at h;omega

private theorem together (O : Multiset α) (v p : α)
    (vp : v≠p) (hv : v∈O) (hp : p∈O) : v ::ₘ {p}≤O:=by
  classical
  obtain ⟨R,rfl⟩:=exists_cons_of_mem hv
  have h : p∈R:=(mem_cons.mp hp).resolve_left (Ne.symm vp)
  exact cons_le_cons _ (singleton_le.mpr h)
end BoxLayer

open scoped BigOperators
namespace BoxLayer
open Multiset
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
variable {α : Type*}

private theorem exchange (O : Multiset α) (c z : α → ℤ) (D M : ℤ)
    (dp : 0<D) (mp : 0<M)
    (cap : ∀ v∈O, -10001*M ≤ 10000*c v ∧ c v≤M)
    (p : α) (hp : p∈O) (h : 99*M≤100*c p) (zp : z p=1)
    (spec : ∀ v∈O,-1≤z v ∧ z v≤D ∧ c v≤z v*c p ∧ (z v-D)*c p<c v)
    (gap : ∀ U≤O,val z U=D → 0<val c U → val c O≤val c U)
    (big : 9999*D*M≤10000*val c O)
    (seed : ∃ S≤O,val z S=D ∧ 0<val c S) :
    val z O≤D:=by
  obtain ⟨U,V,eq,full,cp,adjoin,trade⟩:=optimal O c z D seed
  have uo : U≤O:=by rw [eq];exact Multiset.le_add_right ..
  have vo : V≤O:=by rw [eq];exact Multiset.le_add_left ..
  have live:=gap U uo full cp
  have upper : val c V≤0:=by rw [eq,plus] at live;omega
  have rel : 9999*D*M≤10000*val c U:=by omega
  have choose:=supply U c z D (c p) M dp mp h (fun v hv=>by
    have a:=mem_of_le uo hv
    exact ⟨(spec v a).1,(spec v a).2.2.1,(cap v a).2⟩) full rel
  have pair (v) (hv : v∈O) (ne : v≠p) (e : z v=D-1) :
      val c O≤c v+c p:=by
    have l:=(spec v hv).2.2.2
    rw [e,show D-1-D= -1 by ring,neg_one_mul] at l
    rw [←single c p,←ins]
    apply gap _ (together O v p ne hv hp)
    · rw [ins,single,zp,e];omega
    · rw [ins,single];omega
  have pcap:=(cap p hp).2
  have gt (n : ℤ) (hn : n≤D) : n*M≤D*M:=mul_le_mul_of_nonneg_right hn mp.le
  have no_large (v : α) (hv : v∈V) : z v≤1:=by
    by_contra! large
    have ov:=mem_of_le vo hv
    have ne : v≠p:=by intro e;rw [e,zp] at large;omega
    obtain ⟨lo,hi,cost,low⟩:=spec v ov
    have u:=cap v ov
    have d : 2≤D:=by omega
    have short : z v≤D-2:=by
      by_contra! bad
      by_cases t : z v=D
      · rw [t,sub_self,zero_mul] at low
        have r:=gap {v} (singleton_le.mpr ov) (by rw [single,t]) (by rw [single];exact low)
        rw [single] at r;linarith only [r,big,u.2,gt 2 d,mp]
      have y:=pair v ov ne (by omega)
      linarith only [y,big,u.2,pcap,gt 3 (by omega),mp]
    by_cases l : 2*z v≤D
    · obtain ⟨R,ru,zr,lower,ub⟩:=choose _ (by omega) l
      have le:=trade R ru {v} (singleton_le.mpr hv) (by rw [single,zr]) (by
        rw [single]
        linarith only [u.1,ub,mul_le_mul_of_nonneg_right l mp.le,gt 4 (by omega),rel,mp])
      rw [single] at le
      linarith only [lower,le,u.2,mp,
        mul_le_mul_of_nonneg_right (show 2≤z v by omega) mp.le]
    obtain ⟨R,ru,zr,lower,ub⟩:=choose (D-z v) (by omega) (by omega)
    have tv : R+{v}≤O:=by rw [eq];exact add_le_add ru (singleton_le.mpr hv)
    have use:=gap _ tv (by rw [plus,single,zr];omega) (by
      rw [plus,single]
      linarith only [lower,u.1,mp,mul_le_mul_of_nonneg_right (show 2≤D-z v by omega) mp.le])
    rw [plus,single] at use
    linarith only [use,big,ub,u.2,gt 4 (by omega),mp,mul_le_mul_of_nonneg_right
      (show 2*(D-z v)≤D by omega) mp.le]
  have ones (v : α) (hv : v∈V) (zv : z v=1) : 0<c v:=by
    have ov:=mem_of_le vo hv
    have b:=cap v ov
    rcases lt_trichotomy D 2 with d|d|d
    · have l:=(spec v ov).2.2.2
      rw [zv,show D=1 by omega,sub_self,zero_mul] at l;exact l
    · by_cases e : v=p
      · rw [e];omega
      have y:=pair v ov e (by omega)
      linarith only [y,big,pcap,gt 2 d.ge,mp]
    obtain ⟨R,ru,zr,lower,ub⟩:=choose 1 (by norm_num) (by omega)
    have le:=trade R ru {v} (singleton_le.mpr hv) (by rw [single,zr,zv])
      (by rw [single];linarith only [b.1,ub,gt 3 (by omega),rel,mp])
    rw [single] at le
    linarith only [lower,le,mp]
  by_contra! bad
  have plusV : 0<val z V:=by rw [eq,plus,full] at bad;omega
  have has : ∃ v∈V,z v=1:=by
    by_contra! n
    have e:=sum_le_card_nsmul (V.map z) 0 (by
      intro x hx;obtain ⟨v,hv,rfl⟩:=mem_map.mp hx
      have:=n v hv;have:=no_large v hv;omega)
    rw [smul_zero] at e
    exact plusV.not_ge e
  obtain ⟨w,hw,zw⟩:=has
  have pw:=ones w hw zw
  have zero (v) (hv : v∈V) (eqv : z v=0) : False:=by
    have ov:=mem_of_le vo hv
    obtain ⟨_,_,le,l⟩:=spec v ov
    rw [eqv,zero_mul] at le
    have cut:=adjoin {v} (singleton_le.mpr hv) (by simp) (by rw [single,eqv]) (by
      rw [single]
      by_cases d : D=1
      · have y:=pair v ov (by intro e;rw [e,zp] at eqv;omega) (by omega)
        linarith only [y,pcap,live,big,mp,gt 1 d.ge]
      linarith only [rel,gt 2 (by omega),mp,(cap v ov).1])
    rw [single] at cut;omega
  have minus (v) (hv : v∈V) (eqv : z v= -1) : False:=by
    have ov:=mem_of_le vo hv
    have weak:=(spec v ov).2.2.1
    rw [eqv,neg_one_mul] at weak
    have strong:=(spec w (mem_of_le vo hw)).2.2.1
    rw [zw,one_mul] at strong
    have ne : v≠w:=by intro t;rw [t,zw] at eqv;omega
    have cut:=adjoin _ (together V v w ne hv hw) (by simp) (by rw [ins,single,eqv,zw];omega) (by
      rw [ins,single]
      by_cases d : D=1
      · have y:=gap {w} (singleton_le.mpr (mem_of_le vo hw)) (by rw [single,zw,d]) (by rw [single];exact pw)
        rw [single] at y
        linarith only [y,live,big,gt 1 d.ge,(cap v ov).1,mp]
      linarith only [rel,gt 2 (by omega),mp,(cap v ov).1,pw])
    rw [ins,single] at cut;omega
  have b:=sum_le_card_nsmul (V.map (fun v=> -c v)) (-1) (by
    intro x hx;obtain ⟨v,hv,rfl⟩:=mem_map.mp hx
    have t:=no_large v hv;have l:=(spec v (mem_of_le vo hv)).1
    have n : z v≠0:=zero v hv;have m : z v≠ -1:=minus v hv
    have:=ones v hv (by omega);omega)
  have neg (R : Multiset α) : (R.map (fun v=> -c v)).sum= -val c R:=by
    induction R using Multiset.induction_on with
    | empty => simp [val]
    | cons a R ih => rw [map_cons,sum_cons,ih,ins,neg_add]
  rw [neg,card_map,nsmul_eq_mul] at b
  have:=card_pos_iff_exists_mem.mpr ⟨w,hw⟩
  omega

end BoxLayer
open BoxLayer

theorem near_maximal_cost_gap_in_a_finite_group_has_one_signed_layer
    {α G : Type*} [AddCommGroup G] [Fintype G] (O : Multiset α)
    (phase : α → G) (c : α → ℤ) (M : ℤ) (mp : 0<M)
    (cap : ∀ v∈O, -10001*M ≤ 10000*c v ∧ c v≤M)
    (zero : (O.map phase).sum=0)
    (large : 9999*(Fintype.card G:ℤ)*M ≤ 10000*(O.map c).sum)
    (gap : ∀ U≤O,(U.map phase).sum=0 → 0<(U.map c).sum → (O.map c).sum≤(U.map c).sum) :
    ∃ p∈O,addOrderOf (phase p)=Fintype.card G ∧ 99*M≤100*c p ∧
      ∃ z : α → ℤ,z p=1 ∧ (O.map z).sum=(Fintype.card G:ℤ) ∧
        ∀ v∈O,-1≤z v ∧ phase v=z v • phase p ∧ c v≤z v*c p := by
  classical
  let D:=Fintype.card G
  have d : 0<D:=Fintype.card_pos
  have dp : 0<(D:ℤ):=by omega
  obtain ⟨p,hp,ord,hc,best,U,uo,uz,rich,free,len,many⟩:=BoxLayer.start O phase c M mp cap zero large gap
  obtain ⟨z,zp,hz⟩:=BoxLayer.coordinates O phase c p hp D rfl d M mp ord hc best cap
  have seed:=BoxLayer.seed O phase c z p hp D rfl d M mp ord hc cap zp hz U uo uz rich free len many
  have same (V) (vo : V≤O) : (V.map phase).sum=BoxLayer.val z V • phase p:=
    BoxLayer.val_phase V phase (phase p) z (fun v hv=>(hz v (Multiset.mem_of_le vo hv)).2.2.1)
  have high:=BoxLayer.exchange O c z D M dp mp cap p hp hc zp (fun v hv=>
    ⟨(hz v hv).1,(hz v hv).2.1,(hz v hv).2.2.2⟩) (fun V vo vz=>gap V vo (by
      rw [same V vo,vz,natCast_zsmul,show D=addOrderOf (phase p) from ord.symm]
      exact addOrderOf_nsmul_eq_zero _)) large seed
  have comp (V : Multiset α) (vo : V≤O) : BoxLayer.val c V≤BoxLayer.val z V*c p:=by
    induction V using Multiset.induction_on with
    | empty => simp [BoxLayer.val]
    | @cons v V ih =>
      rw [BoxLayer.ins,BoxLayer.ins,add_mul]
      exact add_le_add (hz v (Multiset.mem_of_le vo (Multiset.mem_cons_self ..))).2.2.2.1
        (ih (le_trans (Multiset.le_cons_self ..) vo))
  have pos : 0<BoxLayer.val c O:=by
    change 9999*(D:ℤ)*M≤10000*BoxLayer.val c O at large
    linarith only [large,mul_pos dp mp]
  have zp' : 0<BoxLayer.val z O:=pos_of_mul_pos_left (pos.trans_le (comp O le_rfl)) (by omega)
  have z0 : (BoxLayer.val z O).toNat • phase p=0:=by
    rw [←natCast_zsmul,Int.toNat_of_nonneg zp'.le,←same O le_rfl];exact zero
  have dv:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr z0
  rw [ord] at dv
  have low:=Nat.le_of_dvd (by omega) dv
  change Fintype.card G≤_ at low
  have total : BoxLayer.val z O=(D:ℤ):=by dsimp [D] at *;omega
  exact ⟨p,hp,ord,hc,z,zp,total,fun v hv=>⟨(hz v hv).1,(hz v hv).2.2.1,(hz v hv).2.2.2.1⟩⟩
