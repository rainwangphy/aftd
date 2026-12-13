import AFTD.Prelude
import AFTD.Kb.NumberTheory.NearMaximalCostGapInAFiniteGroupHasOneSignedLayer
import AFTD.Kb.NumberTheory.TwoDominantSitesLeaveAShiftedAreaGap
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# opposite_dominant_sites_are_removable_in_near_square_atoms

Topic: elementary_number_theory   Node: 5d61ff67c9bd

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 gives the sharp three-site value and the asymptotic lower bound for unrestricted support.

Let X and Y be natural numbers at least five and m a natural number at least 10000. Let a,b be integral sites in the square of radius m with first coordinates strictly above m/2 and below −m/2 respectively and positive determinant. Suppose X copies of a, Y copies of b and a multiset O in the square form a minimal zero-sum multiset of length at least 4m²−2m, with 100000 times the size of O at most m². For every submultiset U of O and integers x,y with xa+yb+sum U zero, the signed length x+y+card U is at most zero or at least the full length.
-/

namespace BoxDuo
open Multiset
open scoped BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
private def planar_anchor_lattice (a b : ℤ×ℤ) : Submodule ℤ (Fin 2 → ℤ) :=
  LinearMap.range (Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ))

private theorem planar_anchor_lattice_mem (a b p : ℤ×ℤ) :
    ![p.1,p.2] ∈ planar_anchor_lattice a b ↔
      ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
  change (∃ w : Fin 2 → ℤ,Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ) w=_) ↔ _
  constructor
  · rintro ⟨w,he⟩
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    exact ⟨w 0,w 1,by linarith only [h0],by linarith only [h1]⟩
  · rintro ⟨u,v,h0,h1⟩
    refine ⟨![u,v],?_⟩
    funext i;fin_cases i <;> simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> linarith only [h0,h1]

private theorem planar_anchor_quotient_card (a b : ℤ×ℤ) (hd : davenport_det a b ≠ 0) :
    Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b)=(davenport_det a b).natAbs := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a.1,b.1;a.2,b.2]
  let f := Matrix.toLin' A
  have det : A.det=davenport_det a b := by simp [A,Matrix.det_fin_two,davenport_det,mul_comm]
  have inj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero (det ▸ hd)
  let e := LinearEquiv.ofInjective f inj
  have H := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det f).natAbs=Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b) at H
  rw [LinearMap.det_toLin',det] at H
  exact H.symm

private theorem conc_box {m : ℕ} (z : ℤ×ℤ) (hz : z∈int_box_two m) :
    |z.1|≤(m:ℤ) ∧ |z.2|≤(m:ℤ) := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hz
  exact ⟨abs_le.mpr hz.1,abs_le.mpr hz.2⟩

private theorem avoid {a b : ℤ×ℤ} {X Y : ℕ} {O : Multiset (ℤ×ℤ)}
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O))
    (U : Multiset (ℤ×ℤ)) (us : U≤O) (x y : ℤ) (xp : 0≤x) (xu : x<X) (yp : 0≤y) (yu : y<Y)
    (ex : x*a.1+y*b.1+U.sum.1=0) (ey : x*a.2+y*b.2+U.sum.2=0) (nz : 0<x+y+U.card) : False:=by
  let K:=replicate x.toNat a+replicate y.toNat b+U
  have cx : (x.toNat:ℤ)=x := Int.toNat_of_nonneg xp
  have cy : (y.toNat:ℤ)=y := Int.toNat_of_nonneg yp
  have ksub : K≤replicate X a+replicate Y b+O := add_le_add (add_le_add
    ((replicate_le_replicate a).mpr (by omega)) ((replicate_le_replicate b).mpr (by omega))) us
  have kn : K≠0 := by
    intro h;have z:=congrArg card h
    simp only [K,card_add,card_replicate,card_zero] at z;omega
  have kz : K.sum=0 := by
    dsimp [K];rw [sum_add,sum_add,sum_replicate,sum_replicate]
    apply Prod.ext
    · simpa [nsmul_eq_mul,cx,cy] using ex
    · simpa [nsmul_eq_mul,cx,cy] using ey
  have eq:=congrArg card (atom.2.2 _ ksub kn kz)
  simp only [K,card_add,card_replicate] at eq
  have:=card_le_card us
  omega

private def w (a b v : ℤ×ℤ) : ℤ :=
  (b.1-a.1)*v.2-(b.2-a.2)*v.1-2*davenport_det a b

private theorem balance (a b : ℤ×ℤ) (U : Multiset (ℤ×ℤ)) (x y : ℤ)
    (ex : x*a.1+y*b.1+U.sum.1=0) (ey : x*a.2+y*b.2+U.sum.2=0) :
    (U.map (w a b)).sum=davenport_det a b*(x+y-2*U.card):=by
  have e (V : Multiset (ℤ×ℤ)) : (V.map (w a b)).sum=
      (b.1-a.1)*V.sum.2-(b.2-a.2)*V.sum.1-2*davenport_det a b*V.card:=by
    induction V using Multiset.induction_on with
    | empty => simp
    | cons p V ih =>
      rw [map_cons,sum_cons,sum_cons,card_cons,Prod.fst_add,Prod.snd_add,ih]
      simp only [w,Nat.cast_add,Nat.cast_one]
      ring
  rw [e]
  unfold davenport_det
  linear_combination (b.1-a.1)*ey-(b.2-a.2)*ex

private theorem sides {m : ℕ} {a b : ℤ×ℤ} (ha : a∈int_box_two m) (hb : b∈int_box_two m) :
    |b.1-a.1|≤2*(m:ℤ) ∧ |b.2-a.2|≤2*(m:ℤ):=by
  obtain ⟨f,g⟩:=conc_box _ ha
  obtain ⟨h,i⟩:=conc_box _ hb
  simp only [abs_eq_max_neg] at *;constructor <;> omega

private theorem cap {m : ℕ} {a b v : ℤ×ℤ} (ha : a∈int_box_two m) (hb : b∈int_box_two m)
    (hv : v∈int_box_two m) :
    |w a b v+2*davenport_det a b|≤4*(m:ℤ)^2:=by
  obtain ⟨f,g⟩:=sides ha hb
  obtain ⟨h,i⟩:=conc_box _ hv
  unfold w
  rw [sub_add_cancel]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have u:=mul_le_mul f i (abs_nonneg _) (by positivity)
  have t:=mul_le_mul g h (abs_nonneg _) (by positivity)
  linarith only [u,t]

private theorem close {m : ℕ} {a b p v : ℤ×ℤ} (ha : a∈int_box_two m) (hb : b∈int_box_two m)
    (hp : p∈int_box_two m) (hv : v∈int_box_two m) (high : 99*(4*(m:ℤ)^2)≤100*w a b p)
    (h : w a b v+w a b p≤0) (mpos : 0< m) : 2*|v.1+p.1|<(m:ℤ):=by
  obtain ⟨f,g⟩:=sides ha hb
  obtain ⟨i,j⟩:=conc_box _ hv
  obtain ⟨k,l⟩:=conc_box _ hp
  by_contra! bad
  have y : |p.2-v.2|≤2*(m:ℤ):=by simp only [abs_eq_max_neg] at *;omega
  have x : |2*(p.1-v.1)|≤3*(m:ℤ):=by simp only [abs_eq_max_neg] at *;omega
  have u:=mul_le_mul f y (abs_nonneg _) (by positivity)
  have t:=mul_le_mul g x (abs_nonneg _) (by positivity)
  rw [←abs_mul] at u t
  unfold w at high h
  have pos : 0<(m:ℤ)^2:=by positivity
  linarith only [high,h,(abs_le.mp u).2,(abs_le.mp t).1,pos]

private theorem tiny {m X Y : ℕ} {a b : ℤ×ℤ} {O : Multiset (ℤ×ℤ)}
    (ax : (m:ℤ)<2*a.1) (bx : 2*b.1< -(m:ℤ)) (xl : 5≤X) (yl : 5≤Y)
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O))
    (d : 0<davenport_det a b) (U : Multiset (ℤ×ℤ)) (us : U≤O)
    (lift : ∃ x y : ℤ,x*a.1+y*b.1+U.sum.1=0 ∧ x*a.2+y*b.2+U.sum.2=0)
    (small : (U.map (w a b)).sum≤0)
    (size : (U.card=1 ∧ |U.sum.1|≤(m:ℤ)) ∨ (U.card=2 ∧ 2*|U.sum.1|<(m:ℤ))) :
    (U.map (w a b)).sum+3*davenport_det a b*U.card≤0:=by
  obtain ⟨x,y,ex,ey⟩:=lift
  rw [balance _ _ U x y ex ey] at small ⊢
  have h : x+y≤2*(U.card:ℤ):=by
    by_contra! bad; exact (mul_pos d (sub_pos.mpr bad)).not_ge small
  suffices x+y+U.card≤0 by
    linarith only [mul_nonpos_of_nonneg_of_nonpos d.le this]
  by_contra! pos
  have xp : 0≤x:=by
    by_contra! bad
    have u:=mul_le_mul_of_nonneg_right (show x≤ -1 by omega) (show 0≤a.1 by omega)
    rcases size with s|s
    · have t:=mul_le_mul_of_nonpos_right (show 1≤y by omega) (show b.1≤0 by omega)
      linarith only [t,u,ex,ax,bx,(abs_le.mp s.2).2]
    · have t:=mul_nonpos_of_nonneg_of_nonpos (show 0≤y by omega) (show b.1≤0 by omega)
      linarith only [t,u,ex,ax,s.2,le_abs_self U.sum.1]
  have yp : 0≤y:=by
    by_contra! bad
    have u:=mul_le_mul_of_nonpos_right (show y≤ -1 by omega) (show b.1≤0 by omega)
    rcases size with s|s
    · have t:=mul_le_mul_of_nonneg_right (show 1≤x by omega) (show 0≤a.1 by omega)
      linarith only [t,u,ex,ax,bx,(abs_le.mp s.2).1]
    · have t:=mul_nonneg xp (show 0≤a.1 by omega)
      linarith only [t,u,ex,bx,s.2,neg_le_abs U.sum.1]
  exact avoid atom U us x y xp (by omega) yp (by omega) ex ey pos


private theorem sign_bound {G : Type*} [AddCommGroup G] {m X Y : ℕ} {a b : ℤ×ℤ}
    {O : Multiset (ℤ×ℤ)} (phase : ℤ×ℤ → G)
    (mpos : 0< m) (ha : a∈int_box_two m) (hb : b∈int_box_two m)
    (ax : (m:ℤ)<2*a.1) (bx : 2*b.1< -(m:ℤ)) (xl : 5≤X) (yl : 5≤Y)
    (box : ∀ q∈O,q∈int_box_two m)
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O))
    (d : 0<davenport_det a b)
    (lift : ∀ U : Multiset (ℤ×ℤ), (U.map phase).sum=0 →
       ∃ x y : ℤ,x*a.1+y*b.1+U.sum.1=0 ∧ x*a.2+y*b.2+U.sum.2=0)
    (p : ℤ×ℤ) (hp : p∈O) (high : 99*(4*(m:ℤ)^2)≤100*w a b p)
    (z : ℤ×ℤ → ℤ) (zp : z p=1)
    (spec : ∀ q∈O,-1≤z q ∧ phase q=z q • phase p ∧ w a b q≤z q*w a b p) :
    ∀ q∈O,w a b q+3*davenport_det a b≤z q*(w a b p+3*davenport_det a b):=by
  intro q hq
  obtain ⟨l,e,u⟩:=spec q hq
  rcases lt_trichotomy (z q) 0 with h|h|h
  · have v : z q= -1:=by omega
    rw [v] at e u ⊢
    have ne : q≠p:=by intro eq;rw [eq,zp] at v;omega
    have small : w a b q+w a b p≤0:=by linarith only [u]
    have s:=close ha hb (box p hp) (box q hq) high small mpos
    let U:=q ::ₘ ({p} : Multiset (ℤ×ℤ))
    have sub : U≤O:=by
      obtain ⟨T,t⟩:=Multiset.exists_cons_of_mem hq
      have hm : p∈T:=by rw [t,mem_cons] at hp;exact hp.resolve_left ne.symm
      rw [t];exact cons_le_cons _ (singleton_le.mpr hm)
    have u0 : (U.map phase).sum=0:=by simp [U,e]
    have bnd:=tiny ax bx xl yl atom d U sub (lift _ u0)
      (by simpa only [U,map_cons,sum_cons,map_singleton,sum_singleton] using small)
      (Or.inr ⟨by simp [U],by simpa only [U,sum_cons,sum_singleton,Prod.fst_add] using s⟩)
    simp only [U,map_cons,sum_cons,map_singleton,sum_singleton,card_cons,card_singleton,
      Nat.cast_add,Nat.cast_one] at bnd
    linarith only [bnd]
  · rw [h] at e u ⊢
    have u0 : (({q} : Multiset (ℤ×ℤ)).map phase).sum=0:=by simp [e]
    have bnd:=tiny ax bx xl yl atom d {q} (singleton_le.mpr hq) (lift _ u0)
      (by simpa using u) (Or.inl ⟨by simp,by simpa using (conc_box _ (box q hq)).1⟩)
    simpa using bnd
  · have r:=mul_le_mul_of_nonneg_right (show 1≤z q by omega) d.le
    linarith only [u,r]

private theorem positive {G : Type*} [AddCommGroup G] {a b : ℤ×ℤ}
    {O : Multiset (ℤ×ℤ)} (phase : ℤ×ℤ → G) (d : 0<davenport_det a b)
    (p : ℤ×ℤ) (ph : 0<w a b p) (ord : (addOrderOf (phase p):ℤ)=davenport_det a b)
    (z : ℤ×ℤ → ℤ) (spec : ∀ q∈O,phase q=z q • phase p)
    (ub : ∀ q∈O,w a b q+3*davenport_det a b≤z q*(w a b p+3*davenport_det a b))
    (U : Multiset (ℤ×ℤ)) (us : U≤O) (uz : (U.map phase).sum=0)
    (up : 0<(U.map (w a b)).sum+3*davenport_det a b*U.card) :
    davenport_det a b≤(U.map z).sum:=by
  have both (V : Multiset (ℤ×ℤ)) (vs : V≤O) :
      (V.map phase).sum=(V.map z).sum • phase p ∧
      (V.map (w a b)).sum+3*davenport_det a b*V.card≤(V.map z).sum*(w a b p+3*davenport_det a b):=by
    induction V using Multiset.induction_on with
    | empty => simp
    | @cons v V ih =>
      have vO:=mem_of_le vs (mem_cons_self ..)
      obtain ⟨eq,le⟩:=ih ((le_cons_self ..).trans vs)
      simp only [map_cons,sum_cons,add_smul,card_cons,Nat.cast_add,Nat.cast_one]
      refine ⟨by rw [eq,spec v vO],?_⟩
      linarith only [le,ub v vO]
  obtain ⟨eq,le⟩:=both U us
  have pos:=pos_of_mul_pos_left (up.trans_le le) (by omega)
  have u0 : (U.map z).sum.toNat • phase p=0:=by
    rw [←natCast_zsmul,Int.toNat_of_nonneg pos.le,←eq,uz]
  have t:=Nat.le_of_dvd (by omega) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr u0)
  omega
end BoxDuo

open Multiset

theorem opposite_dominant_sites_are_removable_in_near_square_atoms
    (m X Y : ℕ) (ml : 10000≤ m) (xl : 5≤X) (yl : 5≤Y) (a b : ℤ×ℤ) (O : Multiset (ℤ×ℤ))
    (ha : a∈int_box_two m) (hb : b∈int_box_two m)
    (ax : (m:ℤ)<2*a.1) (bx : 2*b.1< -(m:ℤ)) (d : 0<davenport_det a b)
    (box : ∀ q∈O,q∈int_box_two m) (few : 100000*O.card≤ m^2)
    (long : 4*m^2≤X+Y+O.card+2*m)
    (atom : multiset_is_minimal_zero_sum (Multiset.replicate X a+Multiset.replicate Y b+O)) :
    ∀ U≤O,∀ x y : ℤ,x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 →
       x+y+U.card≤0 ∨ (X:ℤ)+Y+O.card≤x+y+U.card := by
  classical
  let M:=4*(m:ℤ)^2
  let D:=davenport_det a b
  let c:=BoxDuo.w a b
  have mp : 0< m:=by omega
  have pos : 0<M:=by dsimp [M];positivity
  have ne:=d.ne'

  let H := BoxDuo.planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = (davenport_det a b).natAbs := BoxDuo.planar_anchor_quotient_card a b ne
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr ne)
  letI : Fintype G := Fintype.ofFinite G
  letI : DecidableEq G := Classical.decEq _
  have cardEq : Fintype.card G = (davenport_det a b).natAbs := by rwa [← Nat.card_eq_fintype_card]
  let phase (p : ℤ×ℤ) : G := H.mkQ ![p.1,p.2]
  have mapSum (V : Multiset (ℤ×ℤ)) : (V.map phase).sum=phase V.sum := by
    induction V using Multiset.induction_on with
    | empty =>
      change 0 = H.mkQ ![0,0]
      rw [show (![0,0] : Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
    | @cons v V ih =>
      rw [map_cons,sum_cons,sum_cons,ih]
      dsimp only [phase]
      rw [← _root_.map_add]
      congr 1;funext i;fin_cases i <;> rfl
  have phaseZero (p : ℤ×ℤ) : phase p=0 ↔ ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
    dsimp only [phase];rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact BoxDuo.planar_anchor_lattice_mem ..
  have lift (U : Multiset (ℤ×ℤ)) (uz : (U.map phase).sum=0) :
      ∃ x y : ℤ,x*a.1+y*b.1+U.sum.1=0 ∧ x*a.2+y*b.2+U.sum.2=0:=by
    rw [mapSum,phaseZero] at uz
    obtain ⟨u,v,h,k⟩:=uz
    exact ⟨-u,-v,by linarith only [h],by linarith only [k]⟩
  have de : (Fintype.card G:ℤ)=D:=by
    rw [cardEq,Int.natCast_natAbs,abs_of_pos d]
  have ds : 0<D:=d
  have zero:=atom.2.1
  rw [sum_add,sum_add,sum_replicate,sum_replicate] at zero
  have e:=congrArg Prod.fst zero
  have f:=congrArg Prod.snd zero
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,Prod.smul_snd] at e f
  simp only [nsmul_eq_mul] at e f
  have oz : (O.map phase).sum=0:=by
    rw [mapSum,phaseZero];exact ⟨-X,-Y,by linarith only [e],by linarith only [f]⟩
  have total : (O.map c).sum=D*((X:ℤ)+Y-2*O.card):=BoxDuo.balance a b O X Y e f
  have low : 9999*M≤10000*((X:ℤ)+Y-2*O.card):=by
    have h : 100000*(O.card:ℤ)≤(m:ℤ)^2:=by exact_mod_cast few
    have j : 4*(m:ℤ)^2≤(X:ℤ)+Y+O.card+2*m:=by exact_mod_cast long
    have l : 10000≤(m:ℤ):=by omega
    dsimp [M]
    nlinarith only [h,j,mul_le_mul_of_nonneg_right l (by omega : 0≤(m:ℤ))]
  have rich : 9999*(Fintype.card G:ℤ)*M≤10000*(O.map c).sum:=by
    rw [total,de];linarith only [mul_le_mul_of_nonneg_left low ds.le]
  have side (p) (hp : p∈O) : |c p+2*D|≤M:=BoxDuo.cap ha hb (box p hp)
  have top (p) (hp : p∈O) : c p≤M:=by have:=abs_le.mp (side p hp);omega
  have small : 20000*D≤M:=by
    have u : (O.map c).sum≤(O.card:ℤ)*M:=by
      have bnd:=Multiset.sum_le_card_nsmul (O.map c) M (by
        intro r hr;obtain ⟨p,hp,rfl⟩:=mem_map.mp hr;exact top _ hp)
      rwa [card_map,nsmul_eq_mul] at bnd
    have h : 100000*(O.card:ℤ)≤(m:ℤ)^2:=by exact_mod_cast few
    have h' : 400000*(O.card:ℤ)≤M:=by dsimp [M];linarith only [h]
    rw [de] at rich
    apply le_of_mul_le_mul_right _ pos
    linarith only [u,rich,mul_le_mul_of_nonneg_right h' pos.le,sq_nonneg M]
  have cap (q) (hq : q∈O) : -10001*M≤10000*c q ∧ c q≤M:=by
    have:=abs_le.mp (side q hq);omega
  have gap (U) (us : U≤O) (uz : (U.map phase).sum=0) (up : 0<(U.map c).sum) :
      (O.map c).sum≤(U.map c).sum:=by
    obtain ⟨x,y,ex,ey⟩:=lift _ uz
    have eb : (U.map c).sum=D*(x+y-2*U.card):=BoxDuo.balance a b U x y ex ey
    rw [eb] at up
    rw [eb,total]
    exact mul_le_mul_of_nonneg_left (two_dominant_sites_leave_a_shifted_area_gap m X Y mp a b O
      ax.le bx.le box atom U us x y ex ey (sub_pos.mp (pos_of_mul_pos_right up ds.le))) ds.le
  obtain ⟨p,hp,ord,high,z,zp,layer,spec⟩:=
    near_maximal_cost_gap_in_a_finite_group_has_one_signed_layer O phase c M pos cap oz rich gap
  rw [de] at layer
  have sign:=BoxDuo.sign_bound phase mp ha hb ax bx xl yl box atom d lift p hp high z zp spec
  have ch : 0<c p:=by omega
  have incr:=BoxDuo.positive phase d p ch (by rw [ord,de]) z (fun q hq=>(spec q hq).2.1) sign
  intro U us x y ex ey
  by_contra! bad
  have uz : (U.map phase).sum=0:=by
    rw [mapSum,phaseZero];exact ⟨-x,-y,by linarith only [ex],by linarith only [ey]⟩
  have b : (U.map c).sum=D*(x+y-2*U.card):=BoxDuo.balance a b U x y ex ey
  have u : D≤(U.map z).sum:=by
    apply incr U us uz
    change 0<(U.map c).sum+3*D*U.card
    linarith only [b,mul_pos ds bad.1]
  obtain ⟨V,t⟩:=Multiset.le_iff_exists_add.mp us
  have vs : V≤O:=by rw [t];exact Multiset.le_add_left ..
  have vz : (V.map phase).sum=0:=by
    rw [t,Multiset.map_add,sum_add,uz,zero_add] at oz;exact oz
  have v : D≤(V.map z).sum:=by
    apply incr V vs vz
    change 0<(V.map c).sum+3*D*V.card
    rw [t,Multiset.map_add,sum_add,card_add,Nat.cast_add] at total
    rw [t,card_add,Nat.cast_add] at bad
    linarith only [total,b,mul_pos ds (sub_pos.mpr bad.2)]
  rw [t,Multiset.map_add,sum_add] at layer
  omega
