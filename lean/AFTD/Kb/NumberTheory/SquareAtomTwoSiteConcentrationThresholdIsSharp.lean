import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.PositiveCostQuotientSubatom
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# square_atom_two_site_concentration_threshold_is_sharp

Topic: elementary_number_theory   Node: 696aa2d8012e

Provenance: original. Related work: OP-197, arXiv:2610.16562, Theorem 1 and Conjecture 1. Concentration of minimal zero-sum sequences in the planar square.

For every natural radius m ≥ 2, consider all minimal zero-sum multisets in the closed integer square [−m,m]² with two distinct occupied sites such that fewer than m terms lie outside those sites. Every such multiset has length at most 4m²−2m−1. For each m equality occurs with precisely m−1 terms outside the two sites.
-/

open Multiset

open scoped BigOperators

set_option maxHeartbeats 2300000

set_option maxRecDepth 14000

namespace AftdTwoSiteConcentration

private theorem near_diagonal_small_deficit (m u v w t : ℤ) (mp : 2≤ m)
    (up : 0≤u) (vp : 0≤v) (wp : 0≤w) (tp : 0≤t) (few : u+v+w+t≤3)
    (small : 0< |(m-u)*(-m+t)-(m-v)*(-m+w)|)
    (below : |(m-u)*(-m+t)-(m-v)*(-m+w)|< m) :
    u+v+w+t=3 ∧ m-1≤|(m-u)*(-m+t)-(m-v)*(-m+w)| := by
  have form : (m-u)*(-m+t)-(m-v)*(-m+w)=(t+u-w-v)*m+v*w-u*t := by ring
  rw [form] at small below ⊢
  have hu : u≤3 := by omega
  have hv : v≤3 := by omega
  have hw : w≤3 := by omega
  have ht : t≤3 := by omega
  clear form
  rcases le_total 0 ((t+u-w-v)*m+v*w-u*t) with sign|sign
  · rw [abs_of_nonneg sign] at small below ⊢
    interval_cases u <;> interval_cases v <;> interval_cases w <;> interval_cases t <;>
      norm_num at * <;> omega
  · rw [abs_of_nonpos sign] at small below ⊢
    interval_cases u <;> interval_cases v <;> interval_cases w <;> interval_cases t <;>
      norm_num at * <;> omega

private theorem square_pair_of_small_nonzero_determinant_misses_at_least_three_boundary_steps
    (m : ℤ) (mp : 2≤ m) (a b : ℤ×ℤ)
    (abox : |a.1|≤ m ∧ |a.2|≤ m) (bbox : |b.1|≤ m ∧ |b.2|≤ m)
    (D : ℤ) (dd : D=|davenport_det a b|) (pos : 0<D) (small : D< m)
    (S : ℤ) (span : S=|a.1-b.1|+|a.2-b.2|) :
    3≤4*m-S ∧ (4*m-S=3 → m-1≤D) := by
  obtain ⟨a1,a2⟩:=abox;obtain ⟨b1,b2⟩:=bbox
  rw [abs_le] at a1 a2 b1 b2
  have directed (x y z r : ℤ) (bx : -m≤x ∧ x≤ m) (by' : -m≤y ∧ y≤ m)
      (bz : -m≤z ∧ z≤ m) (br : -m≤r ∧ r≤ m) (xz : z≤x) (yr : r≤y)
      (det : D=|x*r-y*z|) (dif : S=(x-z)+(y-r)) : 3≤4*m-S ∧ (4*m-S=3 → m-1≤D) := by
    by_cases far : 4≤4*m-S
    · omega
    let u:=m-x;let v:=m-y;let w:=m+z;let t:=m+r
    have eq : (m-u)*(-m+t)-(m-v)*(-m+w)=x*r-y*z := by dsimp [u,v,w,t];ring
    have sum : u+v+w+t=4*m-S := by dsimp [u,v,w,t];omega
    have c:=near_diagonal_small_deficit m u v w t mp (by dsimp [u];omega) (by dsimp [v];omega)
      (by dsimp [w];omega) (by dsimp [t];omega) (by omega) (by rw [eq,←det];exact pos)
      (by rw [eq,←det];exact small)
    rw [eq,←det] at c
    omega
  change D=|a.1*b.2-a.2*b.1| at dd
  rcases le_total b.1 a.1 with ax|ax <;> rcases le_total b.2 a.2 with ay|ay
  · exact directed _ _ _ _ a1 a2 b1 b2 ax ay dd (by rw [span,abs_of_nonneg (by omega : 0≤a.1-b.1),abs_of_nonneg (by omega : 0≤a.2-b.2)])
  · apply directed a.1 (-a.2) b.1 (-b.2) a1 (by omega) b1 (by omega) ax (by omega)
    · rw [dd,show a.1*(-b.2)-(-a.2)*b.1= -(a.1*b.2-a.2*b.1) by ring,abs_neg]
    · rw [span,abs_of_nonneg (by omega : 0≤a.1-b.1),abs_of_nonpos (by omega : a.2-b.2≤0)];ring
  · apply directed (-a.1) a.2 (-b.1) b.2 (by omega) a2 (by omega) b2 (by omega) ay
    · rw [dd,show (-a.1)*b.2-a.2*(-b.1)= -(a.1*b.2-a.2*b.1) by ring,abs_neg]
    · rw [span,abs_of_nonpos (by omega : a.1-b.1≤0),abs_of_nonneg (by omega : 0≤a.2-b.2)];ring
  · apply directed (-a.1) (-a.2) (-b.1) (-b.2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [dd,show (-a.1)*(-b.2)-(-a.2)*(-b.1)=a.1*b.2-a.2*b.1 by ring]
    · rw [span,abs_of_nonpos (by omega : a.1-b.1≤0),abs_of_nonpos (by omega : a.2-b.2≤0)];ring

private theorem square_near_length_precludes_two_site_concentration_numerically
    (m D S H L B j : ℤ) (mp : 2≤ m) (dp : 0<D) (bp : 1≤B)
    (outside : 0≤H) (small : H< m) (length : 4*m^2-2*m≤L)
    (full : D*L≤H*(4*m^2)) (spread : S≤2*m+2*B)
    (corner : D< m → 3≤4*m-S ∧ (4*m-S=3 → m-1≤D))
    (num : 0≤j) (order : j≤D) (budget : j≤H)
    (bound : D*(B*L-(B+m)*H)≤j*(B*(D+m*S)-D*(B+m))) : False := by
  have mpos : 0< m := by omega
  have bpos : 0<B := by omega
  have Lpos : 0<L := by nlinarith only [length,mul_nonneg mpos.le (show 0≤ m-2 by omega),mp]
  have dh : D≤H := by
    by_contra! h
    have a:=mul_le_mul_of_nonneg_right (show H+1≤D by omega) Lpos.le
    have k:=mul_le_mul_of_nonneg_left length (show 0≤H+1 by omega)
    have g:=mul_le_mul_of_nonneg_left (show H+1≤ m by omega) (show 0≤2*m by omega)
    nlinarith only [a,k,g,full,mul_pos mpos mpos]
  have low : (B+m)*H < B*L := by
    have z : (m+1)*H < L := by
      have upper:=mul_le_mul_of_nonneg_left (show H≤ m-1 by omega) (by omega : 0≤ m+1)
      nlinarith only [upper,length,mul_nonneg mpos.le (show 0≤ m-2 by omega),mp]
    have k:=mul_nonneg (show 0≤B-1 by omega) (show 0≤L-H by
      have p:=mul_nonneg mpos.le outside;nlinarith only [p,z])
    nlinarith only [k,z]
  have coeff : 0 < B*(D+m*S)-D*(B+m) := by
    by_contra! no
    have a:=mul_nonpos_of_nonneg_of_nonpos num no
    have b:=mul_pos dp (sub_pos.mpr low)
    omega
  have up:=mul_le_mul_of_nonneg_right order coeff.le
  have raw : B*L-(B+m)*H≤B*(D+m*S)-D*(B+m) := by
    exact (mul_le_mul_iff_right₀ dp).mp (bound.trans up)
  let δ:=4*m-S
  have hδ:=corner (by omega)
  change 3≤δ ∧ (δ=3 → m-1≤D) at hδ
  have tight : B*(δ-3)< m-1-D := by
    have l:=mul_le_mul_of_nonneg_left length bpos.le
    have h:=mul_le_mul_of_nonneg_left (show H≤ m-1 by omega) (show 0≤B+m by omega)
    by_contra! no
    have t:=mul_le_mul_of_nonneg_left no mpos.le
    dsimp [δ] at t
    nlinarith only [raw,l,h,t,bpos]
  by_cases three : δ=3
  · rw [three] at tight
    have e:=hδ.2 three
    omega
  by_cases four : δ=4
  · have e : m-2≤B := by dsimp [δ] at four;omega
    rw [four] at tight;omega
  have five : 5≤δ := by omega
  by_cases far : m+2≤δ
  · have p:=mul_le_mul_of_nonneg_right bp (show 0≤δ-3 by omega)
    nlinarith only [p,tight,far,dp]
  have p:=mul_le_mul_of_nonneg_left (show 2≤δ-3 by omega) bpos.le
  have z : m-1≤2*B := by dsimp [δ] at far;omega
  omega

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


private def proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) : Finset G := T.powerset.toFinset.filter (fun U => U ≠ T) |>.image Multiset.sum

private theorem mem_proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (v : G) : v ∈ proper_multiset_subsums T ↔ ∃ U < T,U.sum=v := by
  simp only [proper_multiset_subsums,Finset.mem_image,Finset.mem_filter,Multiset.mem_toFinset,
    Multiset.mem_powerset,lt_iff_le_and_ne]

private theorem atom_proper_subsums_card_superadditive {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Multiset G) (hfree : ∀ U < S+T,U.sum=0 → U=0) :
    (proper_multiset_subsums S).card+(proper_multiset_subsums T).card ≤
      (proper_multiset_subsums (S+T)).card := by
  classical
  let A := proper_multiset_subsums S
  let B := (proper_multiset_subsums T).image (fun t => S.sum+t)
  have sub : A ∪ B ⊆ proper_multiset_subsums (S+T) := by
    intro z hz
    rcases Finset.mem_union.mp hz with a|b
    · obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp a
      exact (mem_proper_multiset_subsums ..).mpr ⟨U,hU.trans_le (Multiset.le_add_right _ _),eU⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp b
      obtain ⟨V,hV,rfl⟩ := (mem_proper_multiset_subsums ..).mp ht
      exact (mem_proper_multiset_subsums ..).mpr ⟨S+V,add_lt_add_right hV _,Multiset.sum_add ..⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hb
    obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp hz
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hb
    obtain ⟨V,hV,ev⟩ := (mem_proper_multiset_subsums ..).mp ht
    let Q := S-U
    have part : Q+U=S := tsub_add_cancel_of_le hU.le
    have qs := congrArg Multiset.sum part
    rw [Multiset.sum_add] at qs
    have qz : (Q+V).sum=0 := by
      rw [Multiset.sum_add]
      apply add_left_cancel (a:=U.sum)
      calc
        _ = S.sum+V.sum := by rw [←qs]; abel
        _ = U.sum := by rw [ev]; exact et.trans eU.symm
        _ = U.sum+0 := (add_zero _).symm
    have qle : Q ≤ S := by rw [←part];exact Multiset.le_add_right _ _
    have qzero := hfree (Q+V) (add_lt_add_of_le_of_lt qle hV) qz
    have q0 : Q=0 := le_antisymm (by simpa only [qzero] using Multiset.le_add_right Q V) (Multiset.zero_le _)
    rw [q0,zero_add] at part
    exact hU.ne part
  have cardB : B.card=(proper_multiset_subsums T).card :=
    Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)
  have H := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis,cardB] at H

private theorem atom_proper_subsums_card_ge_length {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hfree : ∀ U < S,U.sum=0 → U=0) : S.card ≤ (proper_multiset_subsums S).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have eq : a ::ₘ S = S+{a} := by rw [←Multiset.singleton_add,add_comm]
    rw [eq] at hfree ⊢
    have le : S ≤ S+{a} := Multiset.le_add_right _ _
    have old := ih (fun U h => hfree U (h.trans_le le))
    have mem : (0:G) ∈ proper_multiset_subsums {a} := (mem_proper_multiset_subsums ..).mpr
      ⟨0,lt_of_le_of_ne (Multiset.zero_le _) (by simp),by simp⟩
    have card := Finset.card_pos.mpr ⟨_,mem⟩
    have h := atom_proper_subsums_card_superadditive S {a} hfree
    simp only [Multiset.card_add,Multiset.card_singleton];omega


private theorem conc_sum_shift (S : Multiset (ℤ×ℤ)) (F : (ℤ×ℤ) → ℤ) (B C : ℤ) :
    (S.map (fun z => B*F z-C)).sum=B*(S.map F).sum-C*S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih => simp only [map_cons,sum_cons,ih,card_cons,Nat.cast_add,Nat.cast_one];ring

private theorem planar_two_anchor_shifted_cost_bound (a b : ℤ×ℤ) (O : Multiset (ℤ×ℤ))
    (D X Y L B C W : ℤ) (area : D=davenport_det a b) (dp : 0<D) (bp : 0<B)
    (sx : X*a.1+Y*b.1+O.sum.1=0) (sy : X*a.2+Y*b.2+O.sum.2=0)
    (length : X+Y+O.card=L) (long : C*O.card<B*L)
    (bound : ∀ z∈O,(b.1-a.1)*(z.2-a.2)-(b.2-a.2)*(z.1-a.1)≤W)
    (sign : ∀ U≤O,∀ x y : ℤ,x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 →
      C*U.card<B*(x+y+U.card) → 0≤x ∧ 0≤y)
    (minimal : ∀ U≤O,∀ x y : ℤ,0≤x → x≤X → 0≤y → y≤Y →
      x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 → U=0 ∨ U=O) :
    ∃ j : ℤ,0≤j ∧ j≤O.card ∧ j≤D ∧ D*(B*L-C*O.card)≤j*(B*W-D*C) := by
  classical
  let H := planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = D.natAbs := by rw [area];exact planar_anchor_quotient_card a b (area ▸ dp.ne')
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr dp.ne')
  letI : Fintype G := Fintype.ofFinite G
  letI : DecidableEq G := Classical.decEq _
  have cardEq : Fintype.card G = D.natAbs := by rwa [← Nat.card_eq_fintype_card]
  have cardInt : (Fintype.card G:ℤ)=D := by rw [cardEq,Int.natCast_natAbs,abs_of_pos dp]
  let phase (p : ℤ×ℤ) : G := H.mkQ ![p.1,p.2]
  let A (p : ℤ×ℤ) := (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)
  let cost (p : ℤ×ℤ) := B*A p-D*C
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
  have total (V : Multiset (ℤ×ℤ)) (x y : ℤ)
      (xx : x*a.1+y*b.1+V.sum.1=0) (yy : x*a.2+y*b.2+V.sum.2=0) :
      (V.map cost).sum=D*(B*(x+y+V.card)-C*V.card) := by
    have ar:=planar_multiset_signed_area a b V x y xx yy
    change (V.map A).sum=_ at ar
    change (V.map (fun z => B*A z-D*C)).sum=_
    rw [conc_sum_shift,ar,←area];ring
  have gap (U : Multiset (ℤ×ℤ)) (usb : U≤O) (z : (U.map phase).sum=0)
      (pos : 0<(U.map cost).sum) : D*(B*L-C*O.card)≤(U.map cost).sum := by
    rw [mapSum,phaseZero] at z
    obtain ⟨u,v,xx,yy⟩:=z
    let x := -u
    let y := -v
    have px : x*a.1+y*b.1+U.sum.1=0 := by dsimp [x,y];linear_combination xx
    have py : x*a.2+y*b.2+U.sum.2=0 := by dsimp [x,y];linear_combination yy
    have up:=total U x y px py
    have original:=pos
    rw [up] at pos
    have positive:=sub_pos.mp ((mul_pos_iff_of_pos_left dp).mp pos)
    obtain ⟨xb,yb⟩:=sign U usb x y px py positive
    by_contra! small
    obtain ⟨V,part⟩:=Multiset.le_iff_exists_add.mp usb
    have vs : V≤O := part ▸ le_add_left _ _
    have vx : (X-x)*a.1+(Y-y)*b.1+V.sum.1=0 := by rw [part,sum_add,Prod.fst_add] at sx;linear_combination sx-px
    have vy : (X-x)*a.2+(Y-y)*b.2+V.sum.2=0 := by rw [part,sum_add,Prod.snd_add] at sy;linear_combination sy-py
    have rest : C*V.card < B*((X-x)+(Y-y)+V.card) := by
      rw [up] at small
      have e:=(mul_lt_mul_iff_right₀ dp).mp small
      rw [←length,part,card_add,Nat.cast_add] at e
      linarith only [e]
    obtain ⟨cx,cy⟩:=sign V vs (X-x) (Y-y) vx vy rest
    rcases minimal U usb x y xb (by omega) yb (by omega) px py with nil|full
    · simpa [nil] using original
    · rw [full,total O X Y sx sy,length] at small;omega
  have pos : 0<(O.map cost).sum := by rw [total O X Y sx sy,length];exact mul_pos dp (sub_pos.mpr long)
  obtain ⟨U,usb,_,enough,free⟩:=positive_cost_quotient_subatom O phase cost _ (by
    rw [mapSum,phaseZero];exact ⟨-X,-Y,by linarith only [sx],by linarith only [sy]⟩) pos gap
  have card : (U.card:ℤ)≤D := by
    have n:=(atom_proper_subsums_card_ge_length (U.map phase) free).trans (Finset.card_le_univ _)
    rw [card_map] at n
    rw [←cardInt];exact_mod_cast n
  refine ⟨U.card,by positivity,by exact_mod_cast Multiset.card_le_card usb,card,enough.trans ?_⟩
  have bound := Multiset.sum_le_card_nsmul (U.map cost) (B*W-D*C) (by
    intro k hk
    obtain ⟨z,hz,rfl⟩:=mem_map.mp hk
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (bound z (mem_of_le usb hz)) bp.le) _)
  simpa only [card_map,nsmul_eq_mul] using bound

private theorem planar_two_anchor_total_area_cost (a b : ℤ×ℤ) (U : Multiset (ℤ×ℤ)) (x y : ℤ)
    (hx : x*a.1+y*b.1+U.sum.1=0) (hy : x*a.2+y*b.2+U.sum.2=0) :
    (U.map (fun p => (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1))).sum =
      davenport_det a b*(x+y+U.card) := planar_multiset_signed_area a b U x y hx hy

private theorem conc_box {m : ℕ} (z : ℤ×ℤ) (hz : z∈int_box_two m) :
    |z.1|≤(m:ℤ) ∧ |z.2|≤(m:ℤ) := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hz
  exact ⟨abs_le.mpr hz.1,abs_le.mpr hz.2⟩

private theorem conc_sum {m : ℕ} (U : Multiset (ℤ×ℤ)) (inside : ∀ z∈U,z∈int_box_two m) :
    |U.sum.1|≤(m:ℤ)*U.card ∧ |U.sum.2|≤(m:ℤ)*U.card := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    obtain ⟨a,b⟩:=conc_box z (inside z (mem_cons_self ..))
    obtain ⟨x,y⟩:=ih (fun z hz => inside z (mem_cons_of_mem hz))
    have p:=(abs_add_le z.1 S.sum.1).trans (add_le_add a x)
    have q:=(abs_add_le z.2 S.sum.2).trans (add_le_add b y)
    rw [sum_cons,card_cons,Nat.cast_add,Nat.cast_one,Prod.fst_add,Prod.snd_add]
    constructor <;> linarith

private theorem conc_sign (B m n p q r x y : ℤ) (bp : 0<B) (mp : 0≤ m) (np : 0≤n)
    (pn : p≤ -B) (qp : B≤q) (rb : |r|≤ m*n) (eq : x*p+y*q+r=0)
    (long : (B+m)*n<B*(x+y+n)) : 0≤x ∧ 0≤y := by
  obtain ⟨lo,hi⟩:=abs_le.mp rb
  have sum : 0<x+y := by
    by_contra! no
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le no,mul_nonneg mp np,long]
  constructor
  · by_contra! neg
    have yp : 0≤y := by omega
    have h:=mul_nonneg_of_nonpos_of_nonpos neg.le (show p≤0 by omega)
    have t:=mul_le_mul_of_nonneg_left qp yp
    have z:=mul_nonpos_of_nonneg_of_nonpos bp.le neg.le
    nlinarith only [h,t,z,eq,lo,long]
  · by_contra! neg
    have xp : 0≤x := by omega
    have h:=mul_nonpos_of_nonpos_of_nonneg neg.le (show 0≤q by omega)
    have t:=mul_le_mul_of_nonneg_left pn xp
    have z:=mul_nonpos_of_nonneg_of_nonpos bp.le neg.le
    nlinarith only [h,t,z,eq,hi,long]

private theorem conc_integral_min (a b : ℤ×ℤ) (X Y : ℕ) (O : Multiset (ℤ×ℤ))
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O))
    (U : Multiset (ℤ×ℤ)) (us : U≤O) (x y : ℤ) (xp : 0≤x) (xu : x≤X) (yp : 0≤y) (yu : y≤Y)
    (ex : x*a.1+y*b.1+U.sum.1=0) (ey : x*a.2+y*b.2+U.sum.2=0) : U=0 ∨ U=O := by
  by_cases nil : U=0
  · exact Or.inl nil
  right
  let K:=replicate x.toNat a+replicate y.toNat b+U
  have cx : (x.toNat:ℤ)=x := Int.toNat_of_nonneg xp
  have cy : (y.toNat:ℤ)=y := Int.toNat_of_nonneg yp
  have ksub : K≤replicate X a+replicate Y b+O := add_le_add (add_le_add
    ((replicate_le_replicate _).mpr (by omega)) ((replicate_le_replicate _).mpr (by omega))) us
  have kn : K≠0 := by
    intro h;have z:=congrArg card h
    have up:=Multiset.card_pos.mpr nil
    simp only [K,card_add,card_replicate,card_zero] at z;omega
  have kz : K.sum=0 := by
    dsimp [K];rw [sum_add,sum_add,sum_replicate,sum_replicate]
    apply Prod.ext
    · simpa [nsmul_eq_mul,cx,cy] using ex
    · simpa [nsmul_eq_mul,cx,cy] using ey
  have eq:=congrArg card (atom.2.2 _ ksub kn kz)
  simp only [K,card_add,card_replicate] at eq
  by_contra no
  have less:=Multiset.card_lt_card (lt_of_le_of_ne us no)
  omega

private theorem conc_like_sign (a b u X Y : ℤ) (xn : 0≤X) (yn : 0≤Y)
    (s : X*a+Y*b+u=0) (sign : (0≤a ∧ 0≤b) ∨ (a≤0 ∧ b≤0)) :
    X*|a|+Y*|b|=|u| := by
  rcases sign with ⟨ap,bp⟩|⟨an,bn⟩
  · have h:=mul_nonneg xn ap;have k:=mul_nonneg yn bp
    rw [abs_of_nonneg ap,abs_of_nonneg bp,abs_of_nonpos (by omega : u≤0)]
    omega
  · have h:=mul_nonpos_of_nonneg_of_nonpos xn an;have k:=mul_nonpos_of_nonneg_of_nonpos yn bn
    rw [abs_of_nonpos an,abs_of_nonpos bn,abs_of_nonneg (by omega : 0≤u)]
    linarith only [s]

private theorem near_square_atom_needs_radius_many_occurrences_outside_two_independent_sites
    (m X Y : ℕ) (hm : 2≤ m) (a b : ℤ×ℤ) (O : Multiset (ℤ×ℤ))
    (ab : a∈int_box_two m) (bb : b∈int_box_two m) (box : ∀ z∈O,z∈int_box_two m)
    (det : 0<davenport_det a b)
    (atom : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O))
    (near : 4*(m:ℤ)^2-2*m ≤ X+Y+(O.card:ℤ)) : m≤O.card := by
  classical
  let d:=davenport_det a b
  let S:=|a.1-b.1|+|a.2-b.2|
  let B:=max 0 (max (max (min (-a.1) b.1) (min a.1 (-b.1))) (max (min (-a.2) b.2) (min a.2 (-b.2))))
  let A:=fun p : ℤ×ℤ => (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)
  have m2 : (2:ℤ)≤ m := by exact_mod_cast hm
  obtain ⟨ax,ay⟩:=conc_box a ab;obtain ⟨bx,by'⟩:=conc_box b bb
  rw [abs_le] at ax ay bx by'
  let L:ℤ:=(X:ℤ)+Y+O.card
  change 4*(m:ℤ)^2-2*m ≤ L at near
  have dp : 0<d := det
  have xn : 0≤(X:ℤ) := by positivity
  have yn : 0≤(Y:ℤ) := by positivity
  have h0 : (0:ℤ)≤O.card := by positivity
  have whole:=atom.2.1
  rw [sum_add,sum_add,sum_replicate,sum_replicate] at whole
  have ex : (X:ℤ)*a.1+Y*b.1+O.sum.1=0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst whole
  have ey : (X:ℤ)*a.2+Y*b.2+O.sum.2=0 := by simpa [nsmul_eq_mul] using congrArg Prod.snd whole
  by_contra! small
  have h : (O.card:ℤ)< m := by exact_mod_cast small
  have bp : 0<B := by
    by_contra! z
    have same (p q : ℤ) (e : max (min (-p) q) (min p (-q))≤0) :
        (0≤p ∧ 0≤q) ∨ (p≤0 ∧ q≤0) := by omega
    have sx:=conc_like_sign _ _ _ _ _ xn yn ex (same _ _ (by dsimp [B] at z;omega))
    have sy:=conc_like_sign _ _ _ _ _ xn yn ey (same _ _ (by dsimp [B] at z;omega))
    have na : 1≤|a.1|+|a.2| := by
      by_contra! zero
      have r:=abs_nonneg a.1;have t:=abs_nonneg a.2
      have p : a.1=0 := abs_eq_zero.mp (by omega)
      have q : a.2=0 := abs_eq_zero.mp (by omega)
      simp [davenport_det,p,q] at det
    have nb : 1≤|b.1|+|b.2| := by
      by_contra! zero
      have r:=abs_nonneg b.1;have t:=abs_nonneg b.2
      have p : b.1=0 := abs_eq_zero.mp (by omega)
      have q : b.2=0 := abs_eq_zero.mp (by omega)
      simp [davenport_det,p,q] at det
    have ox:=conc_sum O box
    have p:=mul_le_mul_of_nonneg_left na xn
    have q:=mul_le_mul_of_nonneg_left nb yn
    have up:=mul_le_mul_of_nonneg_left (show (O.card:ℤ)≤ m-1 by omega) (show 0≤2*(m:ℤ)+1 by omega)
    dsimp [L] at near
    nlinarith only [sx,sy,p,q,ox.1,ox.2,up,near,sq_nonneg ((m:ℤ)-1)]
  have chosen : (B≤ -a.1 ∧ B≤b.1) ∨ (B≤a.1 ∧ B≤ -b.1) ∨
      (B≤ -a.2 ∧ B≤b.2) ∨ (B≤a.2 ∧ B≤ -b.2) := by dsimp [B] at bp ⊢;omega
  have signs (U : Multiset (ℤ×ℤ)) (us : U≤O) (x y : ℤ)
      (e : x*a.1+y*b.1+U.sum.1=0) (f : x*a.2+y*b.2+U.sum.2=0)
      (l : (B+m)*U.card < B*(x+y+U.card)) : 0≤x ∧ 0≤y := by
    have ub:=conc_sum U (fun z hz => box z (mem_of_le us hz))
    have go:=conc_sign B m U.card
    rcases chosen with z|z|z|z
    · exact go _ _ _ x y bp (by positivity) (by positivity) (by omega) z.2 ub.1 e l
    · exact go (-a.1) (-b.1) (-U.sum.1) x y bp (by positivity) (by positivity)
        (by omega) z.2 (by simpa using ub.1) (by linear_combination -e) l
    · exact go _ _ _ x y bp (by positivity) (by positivity) (by omega) z.2 ub.2 f l
    · exact go (-a.2) (-b.2) (-U.sum.2) x y bp (by positivity) (by positivity)
        (by omega) z.2 (by simpa using ub.2) (by linear_combination -f) l
  have coord (p q : ℤ) (pa : -(m:ℤ)≤p ∧ p≤ m) (qa : -(m:ℤ)≤q ∧ q≤ m)
      (l : min (-p) q≤B) (r : min p (-q)≤B) : |p-q|≤ m+B := by
    rw [abs_le]
    constructor
    · rcases le_total (-p) q with v|v
      · rw [min_eq_left v] at l;omega
      · rw [min_eq_right v] at l;omega
    · rcases le_total p (-q) with v|v
      · rw [min_eq_left v] at r;omega
      · rw [min_eq_right v] at r;omega
  have both (i j k l : ℤ) : i≤ max 0 (max (max i j) (max k l)) ∧
      j≤ max 0 (max (max i j) (max k l)) ∧ k≤ max 0 (max (max i j) (max k l)) ∧ l≤ max 0 (max (max i j) (max k l)) := by
    exact ⟨(le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..)),
      (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..)),
      (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
      (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))⟩
  obtain ⟨v1,v2,v3,v4⟩:=both (min (-a.1) b.1) (min a.1 (-b.1)) (min (-a.2) b.2) (min a.2 (-b.2))
  have spread : S≤2*(m:ℤ)+2*B := by
    have x:=coord a.1 b.1 ax bx v1 v2;have y:=coord a.2 b.2 ay by' v3 v4;dsimp only [S];omega
  have upper (p : ℤ×ℤ) (hp : p∈O) : A p≤d+m*S := by
    obtain ⟨px,py⟩:=conc_box p (box p hp)
    have t:=mul_le_mul_of_nonneg_left py (abs_nonneg (a.1-b.1))
    have u:=mul_le_mul_of_nonneg_left px (abs_nonneg (a.2-b.2))
    have g:=le_abs_self ((b.1-a.1)*p.2)
    have k:=neg_abs_le ((b.2-a.2)*p.1)
    rw [abs_mul,abs_sub_comm b.1 a.1] at g
    rw [abs_mul,abs_sub_comm b.2 a.2] at k
    dsimp [A,d,S,davenport_det]
    nlinarith only [t,u,g,k]
  have full : d*L ≤ (O.card:ℤ)*(4*(m:ℤ)^2) := by
    have eq:=planar_two_anchor_total_area_cost a b O X Y ex ey
    change (O.map A).sum=d*L at eq
    rw [←eq]
    have bound:=Multiset.sum_le_card_nsmul (O.map A) (4*(m:ℤ)^2) (by
      intro v hv
      obtain ⟨z,hz,rfl⟩:=mem_map.mp hv
      have p:=conc_box z (box z hz)
      exact (le_abs_self _).trans (integer_square_triangle_determinant_bound _ (by positivity) a b z
        ⟨ax.1,ax.2,ay⟩ ⟨bx.1,bx.2,by'⟩ ⟨(abs_le.mp p.1).1,(abs_le.mp p.1).2,abs_le.mp p.2⟩))
    simpa only [card_map,nsmul_eq_mul] using bound
  have low : (B+m)*O.card<B*L := by
    have u:=mul_le_mul_of_nonneg_left (show (O.card:ℤ)≤ m-1 by omega) (show 0≤(m:ℤ)+1 by omega)
    have e : ((m:ℤ)+1)*O.card<L := by
      nlinarith only [u,near,mul_nonneg (show 0≤(m:ℤ) by omega) (show 0≤(m:ℤ)-2 by omega),m2]
    have g:=mul_nonneg (show 0≤B-1 by omega) (show 0≤L-O.card by dsimp [L];omega)
    nlinarith only [g,e]
  obtain ⟨j,jp,jh,jd,cap⟩:=planar_two_anchor_shifted_cost_bound a b O d X Y L B (B+m) (d+m*S)
    rfl dp bp ex ey rfl low upper signs (fun U us x y => conc_integral_min a b X Y O atom U us x y)
  exact square_near_length_precludes_two_site_concentration_numerically m d S O.card L B j m2 dp
    (by omega) h0 h near full spread (fun dd =>
      square_pair_of_small_nonzero_determinant_misses_at_least_three_boundary_steps m m2 a b (conc_box a ab) (conc_box b bb)
        d (abs_of_pos det).symm dp dd S rfl) jp jd jh cap

private theorem conc_break {α : Type*} [DecidableEq α] {S A B : Multiset α} (sub : S≤A+B) :
    ∃ U≤A,∃ V≤B,S=U+V := by
  refine ⟨S∩A,inf_le_right,S-A,?_,?_⟩
  · exact Multiset.sub_le_iff_le_add'.mpr sub
  · rw [add_comm,sub_add_inter]

private theorem conc_primitive_triangle (a b c : ℤ×ℤ) (A B C : ℕ) (pos : 0<C)
    (total : (A:ℤ)*a.1+B*b.1+C*c.1=0 ∧ (A:ℤ)*a.2+B*b.2+C*c.2=0)
    (only : ∀ i≤A,∀ j≤B,∀ k≤C,(i:ℤ)*a.1+j*b.1+k*c.1=0 → (i:ℤ)*a.2+j*b.2+k*c.2=0 →
      (i=0 ∧ j=0 ∧ k=0) ∨ (i=A ∧ j=B ∧ k=C)) :
    multiset_is_minimal_zero_sum (replicate A a+replicate B b+replicate C c) := by
  have calcSum (i j k : ℕ) : (replicate i a+replicate j b+replicate k c).sum=
      ((i:ℤ)*a.1+j*b.1+k*c.1,(i:ℤ)*a.2+j*b.2+k*c.2) := by
    rw [sum_add,sum_add,sum_replicate,sum_replicate,sum_replicate]
    apply Prod.ext <;> simp [nsmul_eq_mul]
  refine ⟨?_,?_,?_⟩
  · intro z
    have s:=congrArg card z
    simp only [card_add,card_replicate,card_zero] at s
    omega
  · rw [calcSum]
    exact Prod.ext total.1 total.2
  · intro U sub nz eq
    obtain ⟨P,p,Q,q,rfl⟩:=conc_break sub
    obtain ⟨I,is,J,js,rfl⟩:=conc_break p
    obtain ⟨i,ia,rfl⟩:=le_replicate_iff.mp is
    obtain ⟨j,jb,rfl⟩:=le_replicate_iff.mp js
    obtain ⟨k,kc,rfl⟩:=le_replicate_iff.mp q
    rw [calcSum] at eq
    rcases only i ia j jb k kc (congrArg Prod.fst eq) (congrArg Prod.snd eq) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · simp at nz
    · rfl

private theorem square_atom_with_fewer_than_radius_terms_outside_two_sites_reaches_one_below_threshold
    (m : ℕ) (hm : 2≤ m) :
    ∃ (a b c : ℤ×ℤ) (X Y H : ℕ),a∈int_box_two m ∧ b∈int_box_two m ∧ c∈int_box_two m ∧
      0<davenport_det a b ∧ c≠a ∧ c≠b ∧ 0<X ∧ 0<Y ∧ H=m-1 ∧
      X+Y+H=4*m^2-2*m-1 ∧ multiset_is_minimal_zero_sum (replicate X a+replicate Y b+replicate H c) := by
  let M:ℤ:=m
  have mp : 2≤M := by dsimp [M];exact_mod_cast hm
  let a : ℤ×ℤ := (M-1,M)
  let b : ℤ×ℤ := (1-M,1-M)
  let c : ℤ×ℤ := (M,-M)
  let X:=2*m*(m-1)
  let Y:=m*(2*m-1)
  let H:=m-1
  have xc : (X:ℤ)=2*M*(M-1) := by dsimp [X,M];push_cast [Nat.cast_sub (show 1≤ m by omega)];ring
  have yc : (Y:ℤ)=M*(2*M-1) := by dsimp [Y,M];push_cast [Nat.cast_sub (show 1≤2*m by omega)];ring
  have hc : (H:ℤ)=M-1 := by dsimp [H,M];rw [Nat.cast_sub (by omega)];simp
  have sum : X+Y+H=4*m^2-2*m-1 := by
    have high : 2*m+1≤4*m^2 := by nlinarith [Nat.mul_le_mul_left m hm]
    have e : ((X+Y+H:ℕ):ℤ)=((4*m^2-2*m-1:ℕ):ℤ) := by
      push_cast [Nat.cast_sub (show 2*m≤4*m^2 by omega),Nat.cast_sub (show 1≤4*m^2-2*m by omega)]
      rw [xc,yc,hc];dsimp [M];ring
    exact_mod_cast e
  refine ⟨a,b,c,X,Y,H,?_,?_,?_,?_,?_,?_,by dsimp [X];exact Nat.mul_pos (by omega) (by omega),by dsimp [Y];exact Nat.mul_pos (by omega) (by omega),rfl,sum,?_⟩
  · simp [a,int_box_two,Finset.mem_Icc,M];omega
  · simp [b,int_box_two,Finset.mem_Icc,M];omega
  · simp [c,int_box_two,Finset.mem_Icc,M]
  · dsimp [a,b,davenport_det];nlinarith only [mp]
  · intro eq;have f:=congrArg Prod.fst eq;dsimp [a,c] at f;omega
  · intro eq;have f:=congrArg Prod.fst eq;dsimp [b,c] at f;omega
  · apply conc_primitive_triangle a b c X Y H (by dsimp [H];omega)
    · rw [xc,yc,hc];dsimp [a,b,c];constructor <;> ring
    intro i ia j jb k kc s t
    dsimp [a,b,c] at s t
    have e : (i:ℤ)=2*M*k := by linear_combination t-s
    have f : (M-1)*(j:ℤ)=M*(2*M-1)*k := by linear_combination -s+(M-1)*e
    have eq : (k:ℤ)=(M-1)*((j:ℤ)-(2*M+1)*k) := by linear_combination -f
    have bound : (k:ℤ)≤M-1 := by rw [←hc];exact_mod_cast kc
    let w:ℤ:=(j:ℤ)-(2*M+1)*k
    change (k:ℤ)=(M-1)*w at eq
    have kp : (0:ℤ)≤k := by positivity
    rcases lt_trichotomy w 0 with neg|zero|pos
    · have z:=mul_neg_of_pos_of_neg (by omega : 0<M-1) neg;omega
    · rw [zero,mul_zero] at eq
      have jj : (j:ℤ)=0 := by
        rw [eq,mul_zero] at f
        exact (mul_eq_zero.mp f).resolve_left (by omega)
      have ii : (i:ℤ)=0 := by rw [e,eq,mul_zero]
      left;exact_mod_cast (⟨ii,jj,eq⟩ : (i:ℤ)=0 ∧ (j:ℤ)=0 ∧ (k:ℤ)=0)
    · have t:=mul_le_mul_of_nonneg_left (show 1≤w by omega) (show 0≤M-1 by omega)
      have kk : (k:ℤ)=M-1 := by nlinarith only [t,eq,bound]
      have jj : (j:ℤ)=M*(2*M-1) := by
        apply mul_left_cancel₀ (show M-1≠0 by omega)
        rw [f,kk];ring
      have ii : (i:ℤ)=2*M*(M-1) := by rw [e,kk]
      right;rw [←xc] at ii;rw [←yc] at jj;rw [←hc] at kk
      exact_mod_cast (⟨ii,jj,kk⟩ : (i:ℤ)=X ∧ (j:ℤ)=Y ∧ (k:ℤ)=H)

private theorem pair_proj_zero_bounds (m H X Y A B p : ℤ) (xm : 0≤X) (ym : 0≤Y)
    (mn : 0≤ m) (hn : 0≤H) (ap : 0<A) (bp : 0<B) (am : A≤ m) (bm : B≤ m)
    (sum : -A*X+B*Y+p=0) (short : X<B ∨ Y<A) (abs : |p|≤ m*H) :
    X+Y≤2*m+m*H := by
  have hm:=mul_nonneg mn hn;obtain ⟨lo,hi⟩:=abs_le.mp abs
  rcases short with e|e
  · have ybound : Y≤ m+m*H := by
      by_contra! large
      have k:=mul_le_mul_of_nonneg_left e.le ap.le
      have v:=mul_le_mul_of_nonneg_left am bp.le
      have t:=mul_lt_mul_of_pos_left large bp
      have f:=mul_nonneg hm (show 0≤B-1 by omega)
      nlinarith only [k,v,t,f,sum,lo]
    omega
  · have xbound : X≤ m+m*H := by
      by_contra! large
      have k:=mul_le_mul_of_nonneg_left e.le bp.le
      have v:=mul_le_mul_of_nonneg_left bm ap.le
      have t:=mul_lt_mul_of_pos_left large ap
      have f:=mul_nonneg hm (show 0≤A-1 by omega)
      nlinarith only [k,v,t,f,sum,hi]
    omega

private theorem conc_collinear (m X Y : ℕ) (hm : 2≤ m) (a b : ℤ×ℤ)
    (nz : a≠0 ∧ b≠0) (O : Multiset (ℤ×ℤ))
    (ab : a∈int_box_two m) (bb : b∈int_box_two m) (box : ∀ z∈O,z∈int_box_two m)
    (det : davenport_det a b=0)
    (amin : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O))
    (long : 4*(m:ℤ)^2-2*m≤(X:ℤ)+Y+O.card) : m≤O.card := by
  by_contra! fewer
  have h : (O.card:ℤ)≤ m-1 := by
    have f : (O.card:ℤ)< m := by exact_mod_cast fewer
    omega
  have mp : 2≤(m:ℤ) := by exact_mod_cast hm
  have xn : 0≤(X:ℤ) := by positivity
  have yn : 0≤(Y:ℤ) := by positivity
  obtain ⟨ax,ax',ay,ay'⟩:=show -(m:ℤ)≤a.1 ∧ a.1≤ m ∧ -(m:ℤ)≤a.2 ∧ a.2≤ m from by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at ab
    exact ⟨ab.1.1,ab.1.2,ab.2⟩
  obtain ⟨bx,bx',by1,by2⟩:=show -(m:ℤ)≤b.1 ∧ b.1≤ m ∧ -(m:ℤ)≤b.2 ∧ b.2≤ m from by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at bb
    exact ⟨bb.1.1,bb.1.2,bb.2⟩
  have wh:=amin.2.1
  rw [sum_add,sum_add,sum_replicate,sum_replicate] at wh
  have ex : (X:ℤ)*a.1+Y*b.1+O.sum.1=0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst wh
  have ey : (X:ℤ)*a.2+Y*b.2+O.sum.2=0 := by simpa [nsmul_eq_mul] using congrArg Prod.snd wh
  have lim (U : Multiset (ℤ×ℤ)) (mem : ∀ z∈U,z∈int_box_two m) :
      |U.sum.1|≤(m:ℤ)*U.card ∧ |U.sum.2|≤(m:ℤ)*U.card := by
    induction U using Multiset.induction_on with
    | empty => simp
    | cons z U ih =>
      have b:=mem z (mem_cons_self ..)
      simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at b
      have e:=ih (fun w hw => mem w (mem_cons_of_mem hw))
      have u:=(abs_add_le z.1 U.sum.1).trans (add_le_add (abs_le.mpr b.1) e.1)
      have v:=(abs_add_le z.2 U.sum.2).trans (add_le_add (abs_le.mpr b.2) e.2)
      rw [sum_cons,card_cons,Nat.cast_add,Nat.cast_one,Prod.fst_add,Prod.snd_add];constructor <;> linarith
  have ob:=lim O box
  have block (A B : ℤ) (ap : 0<A) (bp : 0<B) (am : A≤ m) (bm : B≤ m)
      (zx : B*a.1+A*b.1=0) (zy : B*a.2+A*b.2=0) : (X:ℤ)<B ∨ (Y:ℤ)<A := by
    by_contra! fit
    let U:=replicate B.toNat a+replicate A.toNat b
    have ca : (A.toNat:ℤ)=A := Int.toNat_of_nonneg ap.le
    have cb : (B.toNat:ℤ)=B := Int.toNat_of_nonneg bp.le
    have sub : U≤replicate X a+replicate Y b+O := (add_le_add ((replicate_le_replicate a).mpr (by omega))
      ((replicate_le_replicate b).mpr (by omega))).trans (Multiset.le_add_right _ _)
    have un : U≠0 := by intro eq;have q:=congrArg card eq;simp [U] at q;omega
    have uz : U.sum=0 := by
      dsimp [U];rw [sum_add,sum_replicate,sum_replicate]
      apply Prod.ext <;> first | simpa [nsmul_eq_mul,ca,cb] using zx | simpa [nsmul_eq_mul,ca,cb] using zy
    have e:=congrArg card (amin.2.2 _ sub un uz)
    simp only [U,card_add,card_replicate] at e
    have eq : (B.toNat:ℤ)+A.toNat=X+Y+(O.card:ℤ) := by exact_mod_cast e
    rw [ca,cb] at eq
    nlinarith only [eq,am,bm,long,mp,mul_nonneg (show 0≤(m:ℤ) by omega) (show 0≤(m:ℤ)-2 by omega)]
  have finish (k : (X:ℤ)+Y≤2*m+(m:ℤ)*O.card) : False := by
    have p:=mul_le_mul_of_nonneg_left h (show 0≤(m:ℤ)+1 by omega)
    nlinarith only [k,p,long,mp,mul_nonneg (show 0≤(m:ℤ)-2 by omega) (show 0≤(m:ℤ) by omega)]
  change a.1*b.2-a.2*b.1=0 at det
  by_cases neg1 : a.1<0 ∧ 0<b.1
  · have pick:=block (-a.1) b.1 (by omega) neg1.2 (by omega) bx' (by ring) (by linear_combination -det)
    exact finish (pair_proj_zero_bounds m O.card X Y (-a.1) b.1 O.sum.1 xn yn (by positivity) (by positivity)
      (by omega) neg1.2 (by omega) bx' (by linear_combination ex) pick ob.1)
  by_cases pos1 : b.1<0 ∧ 0<a.1
  · have pick:=block a.1 (-b.1) pos1.2 (by omega) ax' (by omega) (by ring) (by linear_combination det)
    exact finish (pair_proj_zero_bounds m O.card X Y a.1 (-b.1) (-O.sum.1) xn yn (by positivity) (by positivity)
      pos1.2 (by omega) ax' (by omega) (by linear_combination -ex) pick (by simpa using ob.1))
  by_cases neg2 : a.2<0 ∧ 0<b.2
  · have pick:=block (-a.2) b.2 (by omega) neg2.2 (by omega) by2 (by linear_combination det) (by ring)
    exact finish (pair_proj_zero_bounds m O.card X Y (-a.2) b.2 O.sum.2 xn yn (by positivity) (by positivity)
      (by omega) neg2.2 (by omega) by2 (by linear_combination ey) pick ob.2)
  by_cases pos2 : b.2<0 ∧ 0<a.2
  · have pick:=block a.2 (-b.2) pos2.2 (by omega) ay' (by omega) (by linear_combination -det) (by ring)
    exact finish (pair_proj_zero_bounds m O.card X Y a.2 (-b.2) (-O.sum.2) xn yn (by positivity) (by positivity)
      pos2.2 (by omega) ay' (by omega) (by linear_combination -ey) pick (by simpa using ob.2))
  have same (p q o : ℤ) (abs : |o|≤(m:ℤ)*O.card) (sum : (X:ℤ)*p+Y*q+o=0)
      (n : ¬(p<0 ∧ 0<q)) (v : ¬(q<0 ∧ 0<p)) : (X:ℤ)*|p|+Y*|q|≤(m:ℤ)*O.card := by
    rcases (show (0≤p ∧ 0≤q) ∨ (p≤0 ∧ q≤0) by omega) with ⟨pp,qp⟩|⟨pp,qp⟩
    · rw [abs_of_nonneg pp,abs_of_nonneg qp];have lo:=(abs_le.mp abs).1;omega
    · rw [abs_of_nonpos pp,abs_of_nonpos qp];have hi:=(abs_le.mp abs).2;linarith only [sum,hi]
  have sx:=same _ _ _ ob.1 ex neg1 pos1
  have sy:=same _ _ _ ob.2 ey neg2 pos2
  have na : 1≤|a.1|+|a.2| := by
    by_contra! z
    have h:=abs_nonneg a.1;have k:=abs_nonneg a.2
    exact nz.1 (Prod.ext (abs_eq_zero.mp (by omega)) (abs_eq_zero.mp (by omega)))
  have nb : 1≤|b.1|+|b.2| := by
    by_contra! z
    have h:=abs_nonneg b.1;have k:=abs_nonneg b.2
    exact nz.2 (Prod.ext (abs_eq_zero.mp (by omega)) (abs_eq_zero.mp (by omega)))
  have p:=mul_le_mul_of_nonneg_left na xn
  have q:=mul_le_mul_of_nonneg_left nb yn
  have up:=mul_le_mul_of_nonneg_left h (show 0≤2*(m:ℤ)+1 by omega)
  nlinarith only [p,q,up,sx,sy,long,sq_nonneg ((m:ℤ)-1)]

private theorem near_square_atom_has_at_least_radius_occurrences_outside_any_two_support_sites
    (m : ℕ) (hm : 2≤ m) (S : Multiset (ℤ×ℤ)) (box : ∀ p∈S,p∈int_box_two m)
    (atom : multiset_is_minimal_zero_sum S) (near : 4*(m:ℤ)^2-2*m≤S.card)
    (a b : ℤ×ℤ) (av : a∈S) (bv : b∈S) (ne : a≠b) :
    m ≤ (S.filter (fun p => p≠a ∧ p≠b)).card := by
  classical
  let O:=S.filter (fun p => p≠a ∧ p≠b)
  let R:=S.filter (fun p => p≠a)
  let X:=S.count a
  let Y:=R.count b
  have eq : replicate X a+replicate Y b+O=S := by
    have x:=filter_add_not (·=a) S
    have y:=filter_add_not (·=b) R
    rw [filter_eq'] at x y
    have ro : R.filter (fun p => p≠b)=O := by simp [R,O,filter_filter,and_comm]
    rw [ro] at y
    change replicate X a+R=S at x
    change replicate Y b+O=R at y
    rw [add_assoc,y];exact x
  have orig : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O) := eq ▸ atom
  have count : X+Y+O.card=S.card := by simpa only [card_add,card_replicate] using congrArg card eq
  have lens : 4*(m:ℤ)^2-2*m≤(X:ℤ)+Y+O.card := by exact_mod_cast (show 4*(m:ℤ)^2-2*m≤((X+Y+O.card:ℕ):ℤ) by rw [count];exact near)
  have ob (p) (mem : p∈O) : p∈int_box_two m := box p (mem_filter.mp mem).1
  have nz (p : ℤ×ℤ) (mem : p∈S) : p≠0 := by
    rintro rfl
    have one : ({(0,0)}:Multiset (ℤ×ℤ))≤S := singleton_le.mpr mem
    have e:=congrArg card (atom.2.2 _ one (by simp) (by simp))
    simp only [card_singleton] at e
    have mp : (2:ℤ)≤ m := by exact_mod_cast hm
    have s : (S.card:ℤ)=1 := by exact_mod_cast e.symm
    nlinarith only [s,near,mp,sq_nonneg ((m:ℤ)-1)]
  rcases lt_trichotomy 0 (davenport_det a b) with pos|zero|neg
  · exact near_square_atom_needs_radius_many_occurrences_outside_two_independent_sites m X Y hm a b O
      (box a av) (box b bv) ob pos orig lens
  · exact conc_collinear m X Y hm a b ⟨nz a av,nz b bv⟩ O (box a av) (box b bv) ob zero.symm orig lens
  · have pos : 0<davenport_det b a := by dsimp [davenport_det] at neg ⊢;linarith only [neg]
    exact near_square_atom_needs_radius_many_occurrences_outside_two_independent_sites m Y X hm b a O
      (box b bv) (box a av) ob pos (by simpa only [add_comm (replicate Y b) (replicate X a)] using orig)
      (by linarith only [lens])

end AftdTwoSiteConcentration

open AftdTwoSiteConcentration

theorem square_atom_two_site_concentration_threshold_is_sharp (m : ℕ) (hm : 2 ≤ m) :
    (∀ S : Multiset (ℤ×ℤ), (∀ p∈S,p∈int_box_two m) → multiset_is_minimal_zero_sum S →
      ∀ a∈S,∀ b∈S,a≠b → (S.filter (fun p => p≠a ∧ p≠b)).card < m →
      S.card ≤ 4*m^2-2*m-1) ∧
    ∃ S : Multiset (ℤ×ℤ), (∀ p∈S,p∈int_box_two m) ∧ multiset_is_minimal_zero_sum S ∧
      ∃ a∈S,∃ b∈S,a≠b ∧ (S.filter (fun p => p≠a ∧ p≠b)).card=m-1 ∧
        S.card=4*m^2-2*m-1 := by
  classical
  have ml : 2*m+1 ≤ 4*m^2 := by nlinarith [Nat.mul_le_mul_right m hm]
  have frep (p : ℤ×ℤ → Prop) [DecidablePred p] (k : ℕ) (v : ℤ×ℤ) :
      (replicate k v).filter p = if p v then replicate k v else 0 := by
    by_cases h : p v
    · rw [if_pos h,filter_eq_self]
      intro x hx
      exact (mem_replicate.mp hx).2.symm ▸ h
    · rw [if_neg h,filter_eq_nil]
      intro x hx
      exact (mem_replicate.mp hx).2.symm ▸ h
  constructor
  · intro S box atom a av b bv ne few
    by_contra! large
    have near : 4*m^2-2*m ≤ S.card := by omega
    have zn : 4*(m:ℤ)^2-2*m ≤ S.card := by
      have h : (((4*m^2-2*m:ℕ):ℤ)) ≤ (S.card:ℤ) := by exact_mod_cast near
      rw [Nat.cast_sub (by omega : 2*m≤4*m^2)] at h
      push_cast at h
      exact h
    exact (not_le_of_gt few) (near_square_atom_has_at_least_radius_occurrences_outside_any_two_support_sites
      m hm S box atom zn a b av bv ne)
  · obtain ⟨a,b,c,X,Y,H,ab,bb,cb,d,ac,bc,xp,yp,hh,sz,atom⟩:=
      square_atom_with_fewer_than_radius_terms_outside_two_sites_reaches_one_below_threshold m hm
    let S:=replicate X a+replicate Y b+replicate H c
    have ne : a≠b := by
      rintro rfl;simp [davenport_det,mul_comm] at d
    refine ⟨S,?_,atom,a,?_,b,?_,ne,?_,?_⟩
    · intro z hz
      simp only [S,mem_add,mem_replicate] at hz
      rcases hz with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
      exact ab
      exact bb
      exact cb
    · simp [S,mem_replicate,xp.ne']
    · simp [S,mem_replicate,yp.ne']
    · simp [S,filter_add,frep,ac,bc,hh]
    · simpa only [S,card_add,card_replicate] using sz
