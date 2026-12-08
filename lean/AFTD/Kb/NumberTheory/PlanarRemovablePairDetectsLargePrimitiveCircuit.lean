import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarCircuitObjective
import AFTD.Kb.NumberTheory.FiniteGroupThreeQuarterAtomCostBound
import AFTD.Kb.NumberTheory.PositiveCostQuotientSubatom
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# planar_removable_pair_detects_large_primitive_circuit

Topic: elementary_number_theory   Node: 99ea0aa19f11

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

For any number of labeled planar columns with a removable independent pair of coordinate constraints, an integral objective of value L with 4L>3M detects a weight-one support triangle of objective at least L, provided every signed triangle objective at those anchors is at most M and M≥6.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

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

private theorem finite_group_positive_cost_forces_full_order_term
    {α G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (O : Multiset α) (phase : α → G) (cost : α → ℤ) (L M : ℤ)
    (large : 6 ≤ M) (long : 3*M < 4*L) (cap : ∀ p ∈ O,cost p ≤ M)
    (zero : (O.map phase).sum = 0) (pos : 0 < (O.map cost).sum)
    (gap : ∀ U ≤ O,(U.map phase).sum = 0 → 0 < (U.map cost).sum →
        (Fintype.card G:ℤ)*L ≤ (U.map cost).sum) :
    ∃ p ∈ O, addOrderOf (phase p) = Fintype.card G ∧ L ≤ cost p := by
  classical
  obtain ⟨U,uo,_,bound,free⟩ := positive_cost_quotient_subatom O phase cost _ zero pos gap
  let D : ℤ := Fintype.card G
  have dp : 0 < D := by dsimp [D];exact_mod_cast Fintype.card_pos
  have capU := Multiset.sum_le_card_nsmul (U.map cost) M (by intro v hv;obtain ⟨p,hp,rfl⟩ := mem_map.mp hv;exact cap p (mem_of_le uo hp))
  simp only [card_map,nsmul_eq_mul] at capU
  change D*L ≤ _ at bound
  have many : 3*Fintype.card G < 4*U.card := by
    have left := mul_lt_mul_of_pos_left long dp
    have h : 3*D < 4*(U.card:ℤ) := by
      apply (mul_lt_mul_iff_left₀ (by omega : 0 < M)).mp
      nlinarith only [left,bound,capU]
    dsimp [D] at h;exact_mod_cast h
  by_contra! no
  let B := L-1
  let q := max M L-B
  have q0 : 0 ≤ q := by dsimp [q,B];omega
  have enough : q ≤ B := by dsimp [q,B];omega
  have h := finite_group_three_quarter_atom_cost_bound U phase cost B q q0 enough
    (fun p hp ord => by have := no p (mem_of_le uo hp) ord;dsimp [B];omega)
    (fun p hp => by have := cap p (mem_of_le uo hp);dsimp [q];omega) free many
  change _ ≤ D*B at h
  exact (mul_lt_mul_of_pos_left (show B < L by dsimp [B];omega) dp).not_ge (bound.trans h)

private theorem weighted_circuit_sum_on_kernel {n : ℕ} (P : Fin n → ℤ×ℤ) (w y : Fin n → ℤ) (a b : Fin n)
    (xx : (∑ i,y i*(P i).1) = 0) (yy : (∑ i,y i*(P i).2) = 0) :
    (∑ i,y i*planar_circuit_objective P w a b i) = davenport_det (P a) (P b)*(∑ i,y i*w i) := by
  have term (i : Fin n) : y i*planar_circuit_objective P w a b i = 
      (w a*(P b).1-w b*(P a).1)*(y i*(P i).2)+(w b*(P a).2-w a*(P b).2)*(y i*(P i).1)+
        davenport_det (P a) (P b)*(y i*w i) := by dsimp [planar_circuit_objective,davenport_det];ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,xx,yy]
  simp [Finset.mul_sum]

private theorem obj_count_dot {n : ℕ} (V : Multiset (Fin n)) (f : Fin n → ℤ) :
    (∑ i,(V.count i:ℤ)*f i) = (V.map f).sum := by
  classical
  induction V using Multiset.induction_on with
  | empty => simp
  | cons k V ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [←ih]
    simp only [Multiset.count_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [eq_comm,add_comm]

private theorem obj_expansion_count {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℕ) (k : Fin n) :
    (∑ i ∈ s,Multiset.replicate (c i) i).count k = if k ∈ s then c k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s nv ih =>
    rw [Finset.sum_insert nv,Multiset.count_add,Multiset.count_replicate,ih]
    by_cases e : v = k
    · subst v;simp [nv]
    · simp [e,Ne.symm e]

theorem planar_removable_pair_detects_large_primitive_circuit
    {n : ℕ} (P : Fin n → ℤ×ℤ) (w : Fin n → ℤ) (c : Fin n → ℕ) (a b : Fin n)
    (dp : 0 < davenport_det (P a) (P b)) (L M : ℤ) (large : 6 ≤ M) (long : 3*M < 4*L)
    (len : ∑ i,(c i:ℤ)*w i = L)
    (xx : (∑ i,(c i:ℤ)*(P i).1) = 0) (yy : (∑ i,(c i:ℤ)*(P i).2) = 0)
    (cap : ∀ i,planar_circuit_objective P w a b i ≤ M)
    (gap : ∀ y : Fin n → ℤ,(∑ i,y i*(P i).1) = 0 → (∑ i,y i*(P i).2) = 0 →
      (∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) →
      0 < ∑ i,y i*w i → L ≤ ∑ i,y i*w i) :
    ∃ i : Fin n, i ≠ a ∧ i ≠ b ∧ davenport_triangle_weight (P a) (P b) (P i) = 1 ∧
      L ≤ planar_circuit_objective P w a b i := by
  classical
  let D := davenport_det (P a) (P b)
  let H := planar_anchor_lattice (P a) (P b)
  let G := (Fin 2 → ℤ) ⧸ H
  have ord : Nat.card G = D.natAbs := planar_anchor_quotient_card _ _ dp.ne'
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [ord];exact Int.natAbs_ne_zero.mpr dp.ne')
  letI : Fintype G := Fintype.ofFinite _
  have order : Fintype.card G = D.natAbs := by rwa [←Nat.card_eq_fintype_card]
  have intOrd : (Fintype.card G:ℤ) = D := by rw [order,Int.natCast_natAbs,abs_of_pos dp]
  let I := ∑ i,Multiset.replicate (c i) i
  have ci (i) : I.count i = c i := by simpa [I] using obj_expansion_count Finset.univ c i
  let phase (i : Fin n) : G := H.mkQ ![(P i).1,(P i).2]
  let A := planar_circuit_objective P w a b
  have za : A a = 0 := by dsimp [A,planar_circuit_objective,davenport_det];ring
  have zb : A b = 0 := by dsimp [A,planar_circuit_objective,davenport_det];ring
  have mom (V : Multiset (Fin n)) : (V.map phase).sum = 
      H.mkQ ![(∑ i,(V.count i:ℤ)*(P i).1),(∑ i,(V.count i:ℤ)*(P i).2)] := by
    rw [obj_count_dot,obj_count_dot]
    induction V using Multiset.induction_on with
    | empty =>
      change 0 = H.mkQ ![0,0]
      rw [show (![0,0]:Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
    | cons j V ih =>
      simp only [map_cons,sum_cons,ih,phase]
      rw [←_root_.map_add]
      congr 1;funext i;fin_cases i <;> rfl
  have zI : (I.map phase).sum = 0 := by
    rw [mom];simp only [ci,xx,yy]
    rw [show (![0,0]:Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
  have area := weighted_circuit_sum_on_kernel P w (fun i => (c i:ℤ)) a b xx yy
  have whole : (I.map A).sum = D*L := by rw [←obj_count_dot];simp only [ci];exact area.trans (by rw [len])
  obtain ⟨j,_,full,big⟩ := finite_group_positive_cost_forces_full_order_term I phase A L M large long
    (fun i _ => cap i) zI (by rw [whole];exact mul_pos dp (by omega)) (by
      intro V le vz pos
      rw [mom,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at vz
      obtain ⟨u,v,hx,hy⟩ := (planar_anchor_lattice_mem (P a) (P b)
        ((∑ i,(V.count i:ℤ)*(P i).1),(∑ i,(V.count i:ℤ)*(P i).2))).mp vz
      dsimp at hx hy
      let y (i : Fin n) : ℤ := (V.count i:ℤ)-(if i = a then u else 0)-(if i = b then v else 0)
      have dot (f : Fin n → ℤ) : (∑ i,y i*f i) = (∑ i,(V.count i:ℤ)*f i)-u*f a-v*f b := by
        simp [y,sub_mul,Finset.sum_sub_distrib,ite_mul]
      have zx : (∑ i,y i*(P i).1) = 0 := by rw [dot,hx];ring
      have zy : (∑ i,y i*(P i).2) = 0 := by rw [dot,hy];ring
      have ar := weighted_circuit_sum_on_kernel P w y a b zx zy
      change (∑ i,y i*A i) = D*∑ i,y i*w i at ar
      rw [dot A,za,zb,mul_zero,mul_zero,sub_zero,sub_zero,obj_count_dot] at ar
      rw [ar] at pos ⊢
      rw [intOrd]
      apply mul_le_mul_of_nonneg_left _ dp.le
      apply gap y zx zy _ ((mul_pos_iff_of_pos_left dp).mp pos)
      intro i ia ib
      have h := Multiset.count_le_of_le i le
      rw [ci] at h
      simp [y,ia,ib,h])
  have ind := planar_anchor_quotient_weight_le_index (P a) (P b) (P j) dp
  change davenport_triangle_weight (P a) (P b) (P j) ≤ D.natAbs/addOrderOf (phase j) at ind
  rw [full,order,Nat.div_self (Int.natAbs_pos.mpr dp.ne')] at ind
  have positive : 0 < davenport_triangle_weight (P a) (P b) (P j) :=
    Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr dp.ne')
  refine ⟨j,?_,?_,by omega,big⟩
  · rintro rfl;rw [za] at big;omega
  · rintro rfl;rw [zb] at big;omega
