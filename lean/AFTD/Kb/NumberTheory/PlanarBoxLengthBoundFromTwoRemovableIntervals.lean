import AFTD.Prelude
import AFTD.Kb.NumberTheory.PositiveCostQuotientSubatom
import AFTD.Kb.NumberTheory.FiniteGroupNearFullAtomCostBound
import AFTD.Kb.NumberTheory.PrimitiveSignedBoxTriangleBound
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# planar_box_length_bound_from_two_removable_intervals

Topic: elementary_number_theory   Node: 4e5f5dff9404

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

In a centered integer square of radius m≥2, let two oriented independent anchors and a multiset of other terms give a zero-sum relation of length L. Suppose every submultiset of the other terms closed by signed integral anchor coefficients has signed length at most zero or at least L. Then L≤4m²−q, where q is the least prime not dividing m. The number of distinct other terms is arbitrary.
-/

set_option maxHeartbeats 1200000

open Multiset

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

private theorem planar_anchor_quotient_weight_le_index
    (a b p : ℤ×ℤ) (hd : 0 < davenport_det a b) :
    davenport_triangle_weight a b p ≤ (davenport_det a b).natAbs /
      addOrderOf ((planar_anchor_lattice a b).mkQ ![p.1,p.2]) := by
  classical
  let D := (davenport_det a b).natAbs
  let w := davenport_triangle_weight a b p
  let z := (planar_anchor_lattice a b).mkQ ![p.1,p.2]
  have Dp : 0 < D := Int.natAbs_pos.mpr hd.ne'
  have wD : w ∣ D := Nat.gcd_dvd_right .. 
  have wp : 0 < w := Nat.gcd_pos_of_pos_right _ Dp
  have castDet : (D:ℤ)=davenport_det a b := by dsimp [D];rw [Int.natCast_natAbs,abs_of_pos hd]
  have divides (n : ℤ) (hh : w ∣ n.natAbs) : (w:ℤ) ∣ n := by
    have v : (w:ℤ) ∣ (n.natAbs:ℤ) := by exact_mod_cast hh
    rw [Int.natCast_natAbs] at v
    exact (dvd_abs ..).mp v
  have db := divides _ ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..) : w ∣ (davenport_det b p).natAbs)
  have da := divides _ ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..) : w ∣ (davenport_det p a).natAbs)
  obtain ⟨u,hu⟩ := db
  obtain ⟨v,hv⟩ := da
  let h := D/w
  have hnat : h*w=D := Nat.div_mul_cancel wD
  have he : (h:ℤ)*w=davenport_det a b := by rw [←castDet];exact_mod_cast hnat
  have wne : (w:ℤ) ≠ 0 := by exact_mod_cast wp.ne'
  have hz : h • z=0 := by
    dsimp only [z]
    rw [←_root_.map_nsmul]
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    have vec : h • (![p.1,p.2] : Fin 2 → ℤ)=![(h:ℤ)*p.1,(h:ℤ)*p.2] := by
      funext i;fin_cases i <;> simp [nsmul_eq_mul]
    rw [vec]
    apply (planar_anchor_lattice_mem a b ((h:ℤ)*p.1,(h:ℤ)*p.2)).mpr
    refine ⟨-u,-v,?_,?_⟩
    · apply mul_left_cancel₀ wne
      dsimp [davenport_det] at he hu hv ⊢
      linear_combination p.1*he-a.1*hu-b.1*hv
    · apply mul_left_cancel₀ wne
      dsimp [davenport_det] at he hu hv ⊢
      linear_combination p.2*he-a.2*hu-b.2*hv
  have cardQ := planar_anchor_quotient_card a b hd.ne'
  letI : Finite ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b) := Nat.finite_of_card_ne_zero (by rw [cardQ];exact Dp.ne')
  have ord : 0 < addOrderOf z := addOrderOf_pos z
  have hp : 0 < h := Nat.div_pos (Nat.le_of_dvd Dp wD) wp
  have le := Nat.le_of_dvd hp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  change w ≤ D/addOrderOf z
  apply (Nat.le_div_iff_mul_le ord).mpr
  rw [←hnat,Nat.mul_comm h w]
  exact Nat.mul_le_mul_left w le

private theorem planar_multiset_signed_area (a b : ℤ×ℤ) (U : Multiset (ℤ×ℤ)) (x y : ℤ)
    (hx : x*a.1+y*b.1+U.sum.1=0) (hy : x*a.2+y*b.2+U.sum.2=0) :
    (U.map (fun p => (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1))).sum =
      davenport_det a b*(x+y+U.card) := by
  have atom (V : Multiset (ℤ×ℤ)) :
      (V.map (fun p => (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1))).sum =
      (b.1-a.1)*V.sum.2 - (b.2-a.2)*V.sum.1 + davenport_det a b*V.card := by
    induction V using Multiset.induction_on with
    | empty => simp
    | cons p V ih =>
      simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one,Prod.fst_add,Prod.snd_add,ih,davenport_det]
      ring
  rw [atom]
  unfold davenport_det
  linear_combination (b.1-a.1)*hy-(b.2-a.2)*hx

theorem planar_box_length_bound_from_two_removable_intervals
    (m : ℕ) (hm : 2 ≤ m) (a b : ℤ×ℤ) (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m)
    (O : Multiset (ℤ×ℤ)) (box : ∀ p ∈ O,p ∈ int_box_two m)
    (D : ℤ) (hd : D=davenport_det a b) (dp : 0 < D)
    (X Y L : ℤ) (eqx : X*a.1+Y*b.1+O.sum.1=0) (eqy : X*a.2+Y*b.2+O.sum.2=0)
    (eqL : X+Y+O.card=L)
    (gap : ∀ U ≤ O,∀ x y : ℤ, x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 →
      0 < x+y+U.card → L ≤ x+y+U.card) :
    L ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
  classical
  by_contra! long
  let q : ℤ := nat_least_prime_not_dvd m
  let M : ℤ := 4*(m:ℤ)^2
  let B := M-q
  obtain ⟨qp,_,q2,qm⟩ := nat_least_prime_not_dvd_spec_and_bounds m hm
  have qpos : 0 ≤ q := by dsimp [q];positivity
  have small : q ≤ 2*(m:ℤ) := by dsimp [q];exact_mod_cast q2
  have sqm : q ≤ (m:ℤ)^2 := by dsimp [q];exact_mod_cast qm
  have qm' : nat_least_prime_not_dvd m ≤ 4*m^2 := by omega
  have cast : ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ)=B := by
    dsimp [B,M,q];push_cast [qm'];ring
  rw [cast] at long
  have twoq : 2*q ≤ B := by dsimp [B,M];nlinarith only [sqm,qpos]
  have Lp : 0 < L := by omega
  have Mp : 0 < M := by dsimp [M]; positivity
  have lrat : 5*M < 6*L := by
    by_cases h : m=2
    · subst m
      have Q : nat_least_prime_not_dvd 2 ≤ 3 := Nat.sInf_le
        (s:={p:ℕ | p.Prime ∧ ¬ p ∣ 2}) (show (3:ℕ).Prime ∧ ¬3 ∣ 2 by decide)
      have sq : q ≤ 3 := by dsimp [q];exact_mod_cast Q
      norm_num [B,M] at long ⊢;omega
    · have hi : 3 ≤ (m:ℤ) := by omega
      dsimp [B,M] at long ⊢
      nlinarith only [long,small,mul_nonneg (show 0 ≤ (m:ℤ) by positivity) (show 0 ≤ (m:ℤ)-3 by omega)]
  let H := planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = D.natAbs := by rw [hd];exact planar_anchor_quotient_card a b (hd ▸ dp.ne')
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr dp.ne')
  letI : Fintype G := Fintype.ofFinite G
  letI : DecidableEq G := Classical.decEq _
  have cardEq : Fintype.card G = D.natAbs := by rwa [← Nat.card_eq_fintype_card]
  have cardInt : (Fintype.card G:ℤ)=D := by rw [cardEq,Int.natCast_natAbs,abs_of_pos dp]
  let phase (p : ℤ×ℤ) : G := H.mkQ ![p.1,p.2]
  let A (p : ℤ×ℤ) := (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)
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
    dsimp only [phase];rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact planar_anchor_lattice_mem ..
  have az := planar_multiset_signed_area a b O X Y eqx eqy
  change (O.map A).sum = _ at az
  rw [←hd,eqL] at az
  obtain ⟨U,uo,_,cost,free⟩ := positive_cost_quotient_subatom O phase A (D*L)
    (by rw [mapSum,phaseZero];exact ⟨-X,-Y,by linarith,by linarith⟩)
    (az ▸ mul_pos dp Lp) (by
      intro V vo vz positive
      rw [mapSum,phaseZero] at vz
      obtain ⟨u,v,xx,yy⟩ := vz
      have ix : -u*a.1 + -v*b.1+V.sum.1=0 := by linarith
      have iy : -u*a.2 + -v*b.2+V.sum.2=0 := by linarith
      have e := planar_multiset_signed_area a b V (-u) (-v) ix iy
      change (V.map A).sum=_ at e
      rw [←hd] at e
      rw [e] at positive ⊢
      exact mul_le_mul_of_nonneg_left (gap V vo (-u) (-v) ix iy ((mul_pos_iff_of_pos_left dp).mp positive)) dp.le)
  have point (p) (h : p ∈ int_box_two m) : -(m:ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m:ℤ) ≤ p.2 ∧ p.2 ≤ m := by
    have h' := h
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h'
    obtain ⟨⟨lx,hx⟩,ly,hy⟩ := h'
    exact ⟨lx,hx,ly,hy⟩
  have maxA (p) (hp : p ∈ U) : A p ≤ M := (le_abs_self _).trans (integer_square_triangle_determinant_bound m
    (by positivity) a b p (point a ha) (point b hb) (point p (box p (mem_of_le uo hp))))
  have cardcost := Multiset.sum_le_card_nsmul (U.map A) M (by
    intro z hz;obtain ⟨p,hp,rfl⟩ := mem_map.mp hz;exact maxA p hp)
  simp only [card_map,nsmul_eq_mul] at cardcost
  have many : 5*Fintype.card G < 6*U.card := by
    have left := mul_lt_mul_of_pos_left lrat dp
    have rr : 5*D < 6*(U.card:ℤ) := by
      apply (mul_lt_mul_iff_left₀ Mp).mp
      nlinarith only [left,cost,cardcost]
    rw [←cardInt] at rr
    exact_mod_cast rr
  have bound := finite_group_near_full_atom_cost_bound U phase A B q qpos twoq
    (by
      intro p hp ord
      have w := planar_anchor_quotient_weight_le_index a b p (hd ▸ dp)
      change davenport_triangle_weight a b p ≤ (davenport_det a b).natAbs/addOrderOf (phase p) at w
      rw [ord,cardEq,← hd,Nat.div_self (Int.natAbs_pos.mpr dp.ne')] at w
      have pp : 0 < davenport_triangle_weight a b p :=
        Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (hd ▸ dp.ne'))
      have prim := primitive_signed_box_triangle_bound m hm a b p ha hb (box p (mem_of_le uo hp)) (by omega)
      change (A p).natAbs ≤ _ at prim
      have c : ((A p).natAbs:ℤ) ≤ B := by rw [←cast];exact_mod_cast prim
      rw [Int.natCast_natAbs] at c
      exact (le_abs_self _).trans c)
    (by intro p hp;have h := maxA p hp;dsimp [B];linarith) free many
  rw [cardInt] at bound
  exact (mul_lt_mul_of_pos_left long dp).not_ge (cost.trans bound)
