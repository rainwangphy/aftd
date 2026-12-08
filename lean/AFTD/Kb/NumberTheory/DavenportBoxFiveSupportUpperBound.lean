import AFTD.Prelude
import AFTD.Kb.NumberTheory.FivePointAtomHasTwoRemovableCoordinateIntervals
import AFTD.Kb.NumberTheory.PlanarBoxLengthBoundFromTwoRemovableIntervals
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.NumberTheory.PlanarIntegerCountsOfMinimalMultiset
import AFTD.Kb.NumberTheory.DavenportBoxRankOneMinimalZeroSumBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.Tcs.Support

/-!
# davenport_box_five_support_upper_bound

Topic: elementary_number_theory   Node: 0100f33891a3

Provenance: original. Related work: arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

For every integer radius m≥2, every minimal zero-sum multiset in the centered planar integer box with exactly five distinct vectors has cardinality at most 4m²−q(m), where q(m) is the least prime not dividing m.
-/

set_option maxHeartbeats 1200000

open Multiset

private theorem sum_fin_remove_two {n : ℕ} (a b : Fin n) (ne : a ≠ b) (g : Fin n → ℤ) :
    (∑ i,g i) = g a+g b+∑ i ∈ (Finset.univ.erase a).erase b,g i := by
  have e := Finset.sum_erase_add Finset.univ g (Finset.mem_univ a)
  have f := Finset.sum_erase_add (Finset.univ.erase a) g (show b ∈ Finset.univ.erase a by simp [ne.symm])
  omega

private theorem planar_distinct_removable_length_bound
    (m : ℕ) (hm : 2 ≤ m) (a b : ℤ×ℤ) (ab : a ≠ b) (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m)
    (O : Multiset (ℤ×ℤ)) (box : ∀ p ∈ O,p ∈ int_box_two m)
    (X Y L : ℤ) (eqx : X*a.1+Y*b.1+O.sum.1=0) (eqy : X*a.2+Y*b.2+O.sum.2=0)
    (eqL : X+Y+O.card=L)
    (gap : ∀ U ≤ O,∀ x y : ℤ, x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 →
      0 < x+y+U.card → L ≤ x+y+U.card) :
    L ≤ ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
  rcases lt_trichotomy (davenport_det a b) 0 with neg|zero|pos
  · have rev : 0 < davenport_det b a := by dsimp [davenport_det] at neg ⊢;linarith
    apply planar_box_length_bound_from_two_removable_intervals m hm b a hb ha O box _ rfl rev Y X L
    · linarith only [eqx]
    · linarith only [eqy]
    · linarith only [eqL]
    intro U hu y x xx yy pp
    simpa only [add_comm x y] using gap U hu x y (by linarith only [xx]) (by linarith only [yy]) (by linarith only [pp])
  · have q := (nat_least_prime_not_dvd_spec_and_bounds m hm).2.2.1
    have base : 2*m ≤ 4*m^2-nat_least_prime_not_dvd m := by
      have : 4*m ≤ 4*m^2 := by nlinarith
      omega
    apply le_trans _ (show ((2*m:ℕ):ℤ) ≤ _ by exact_mod_cast base)
    push_cast
    have small (u v : ℤ) (xx : u*a.1+v*b.1=0) (yy : u*a.2+v*b.2=0) (ne : u+v ≠ 0)
        (lo : -(2*(m:ℤ)) ≤ u+v) (hi : u+v ≤ 2*(m:ℤ)) : L ≤ 2*(m:ℤ) := by
      rcases lt_or_gt_of_ne ne with neg|pos
      · have hh := gap 0 (zero_le _) (-u) (-v) (by simp;linear_combination -xx) (by simp;linear_combination -yy) (by simp;omega)
        simp at hh;omega
      · have hh := gap 0 (zero_le _) u v (by simpa using xx) (by simpa using yy) (by simpa using pos)
        simpa using hh.trans (by simpa using hi)
    obtain ⟨ax,ay⟩ := Finset.mem_product.mp ha
    obtain ⟨bx,by'⟩ := Finset.mem_product.mp hb
    obtain ⟨ax1,ax2⟩ := Finset.mem_Icc.mp ax
    obtain ⟨ay1,ay2⟩ := Finset.mem_Icc.mp ay
    obtain ⟨bx1,bx2⟩ := Finset.mem_Icc.mp bx
    obtain ⟨by1,by2⟩ := Finset.mem_Icc.mp by'
    dsimp [davenport_det] at zero
    by_cases k : a.1=b.1
    · have ne : a.2 ≠ b.2 := fun h => ab (Prod.ext k h)
      exact small b.2 (-a.2) (by linear_combination zero) (by ring) (by omega) (by omega) (by omega)
    · exact small b.1 (-a.1) (by ring) (by linear_combination -zero) (by omega) (by omega) (by omega)
  · exact planar_box_length_bound_from_two_removable_intervals m hm a b ha hb O box _ rfl pos X Y L eqx eqy eqL gap

private theorem fin_multiset_count_dot {n : ℕ} (V : Multiset (Fin n)) (f : Fin n → ℤ) :
    (∑ i,(V.count i:ℤ)*f i)=(V.map f).sum := by
  classical
  induction V using Multiset.induction_on with
  | empty => simp
  | cons k V ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [←ih]
    simp only [Multiset.count_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [eq_comm,add_comm]

private theorem fin_multiset_expansion_count {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℕ) (k : Fin n) :
    (∑ i ∈ s,Multiset.replicate (c i) i).count k = if k ∈ s then c k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s nv ih =>
    rw [Finset.sum_insert nv,Multiset.count_add,Multiset.count_replicate,ih]
    by_cases e : v=k
    · subst v;simp [nv]
    · simp [e,Ne.symm e]

private theorem planar_five_rank_two_atom_length_bound
    (m : ℕ) (hm : 2 ≤ m) (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i ∈ int_box_two m) (r s : Fin 5) (det : davenport_det (P r) (P s) ≠ 0)
    (c : Fin 5 → ℕ) (pos : ∀ i,0<c i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y=0 ∨ y=(fun i => (c i:ℤ))) :
    (∑ i,c i) ≤ 4*m^2-nat_least_prime_not_dvd m := by
  classical
  let L : ℤ := ∑ i,(c i:ℤ)
  have long : 1 < L := by
    have lo : (∑ i : Fin 5,(1:ℤ)) ≤ L := Finset.sum_le_sum fun i _ => by have := pos i;omega
    simpa using (show 1 < (∑ i : Fin 5,(1:ℤ)) by norm_num).trans_le lo
  obtain ⟨a,b,ab,gap'⟩ := five_point_atom_has_two_removable_coordinate_intervals P r s det (fun i => (c i:ℤ))
    (fun i => by exact_mod_cast (pos i)) zero minimal (fun _ => 1) L (by simp [L]) long
  have gap (y) (hy : y ∈ planar_five_integral_kernel P) (bounds : ∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) :
      (∑ i,y i) ≤ 0 ∨ L ≤ ∑ i,y i := by simpa using gap' y hy bounds
  let S := (Finset.univ.erase a).erase b
  let I := ∑ i ∈ S,Multiset.replicate (c i) i
  let O := I.map P
  have memS (i : Fin 5) : i ∈ S ↔ i ≠ a ∧ i ≠ b := by simp [S,and_comm]
  have ci (k : Fin 5) : I.count k=if k∈S then c k else 0 := fin_multiset_expansion_count S c k
  let lift (u v : ℤ) (V : Multiset (Fin 5)) (i : Fin 5) : ℤ :=
    if i=a then u else if i=b then v else V.count i
  have dot (u v : ℤ) (V : Multiset (Fin 5)) (le : V ≤ I) (f : Fin 5 → ℤ) :
      (∑ i,lift u v V i*f i)=u*f a+v*f b+(V.map f).sum := by
    have za : V.count a=0 := Nat.le_zero.mp ((Multiset.count_le_of_le a le).trans (by rw [ci,if_neg (by simp [memS])]))
    have zb : V.count b=0 := Nat.le_zero.mp ((Multiset.count_le_of_le b le).trans (by rw [ci,if_neg (by simp [memS])]))
    rw [←fin_multiset_count_dot, sum_fin_remove_two a b ab (fun i => lift u v V i*f i),
      sum_fin_remove_two a b ab (fun i => (V.count i:ℤ)*f i),za,zb]
    simp only [lift,if_pos rfl,if_neg ab.symm,Nat.cast_zero,zero_mul,add_zero,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ia,ib⟩ := (memS i).mp hi
    simp [lift,ia,ib]
  have forms (u v : ℤ) (V : Multiset (Fin 5)) (le : V ≤ I) :
      (∑ i,lift u v V i*(P i).1)=u*(P a).1+v*(P b).1+(V.map P).sum.1 ∧
      (∑ i,lift u v V i*(P i).2)=u*(P a).2+v*(P b).2+(V.map P).sum.2 ∧
      (∑ i,lift u v V i)=u+v+(V.map P).card := by
    have sx : ((V.map P).map (AddMonoidHom.fst ℤ ℤ)).sum=(V.map P).sum.1 := (map_multiset_sum ..).symm
    have sy : ((V.map P).map (AddMonoidHom.snd ℤ ℤ)).sum=(V.map P).sum.2 := (map_multiset_sum ..).symm
    rw [Multiset.map_map] at sx sy
    refine ⟨(dot u v V le (fun i => (P i).1)).trans (congrArg (_+·) sx),
      (dot u v V le (fun i => (P i).2)).trans (congrArg (_+·) sy),?_⟩
    simpa using dot u v V le (fun _ => (1:ℤ))
  have orig : lift (c a) (c b) I=(fun i => (c i:ℤ)) := by
    funext i
    by_cases ia : i=a
    · subst i;simp [lift]
    by_cases ib : i=b
    · subst i;simp [lift,ia]
    simp [lift,ia,ib,ci,(memS i).mpr ⟨ia,ib⟩]
  obtain ⟨fx,fy,fl⟩ := forms (c a) (c b) I le_rfl
  rw [orig] at fx fy fl
  obtain ⟨zx,zy⟩ := zero
  have result := planar_distinct_removable_length_bound m hm (P a) (P b) (inj.ne ab) (box a) (box b) O
    (fun p hp => by obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hp;exact box i) (c a) (c b) L (fx.symm.trans zx)
    (fy.symm.trans zy) fl.symm (by
      intro U hu u v xx yy pp
      obtain ⟨V,le,rfl⟩ := submultiset_lifts_through_map P I U hu
      obtain ⟨dx,dy,dl⟩ := forms u v V le
      have ker : lift u v V ∈ planar_five_integral_kernel P := ⟨dx.trans xx,dy.trans yy⟩
      have sel := gap (lift u v V) ker (by
        intro i ia ib
        have hi := Multiset.count_le_of_le i le
        rw [ci,if_pos ((memS i).mpr ⟨ia,ib⟩)] at hi
        simp [lift,ia,ib,hi])
      rw [dl] at sel
      omega)
  dsimp [L] at result
  exact_mod_cast result

theorem davenport_box_five_support_upper_bound (m : ℕ) (hm : 2 ≤ m)
    (s : Multiset (ℤ×ℤ)) (minimal : multiset_is_minimal_zero_sum s)
    (box : ∀ v ∈ s,v ∈ int_box_two m) (support : s.toFinset.card=5) :
    s.card ≤ 4*m^2-nat_least_prime_not_dvd m := by
  classical
  by_cases line : ∀ u ∈ s,∀ v ∈ s,u.1*v.2-u.2*v.1=0
  · have small := davenport_box_rank_one_minimal_zero_sum_bound m hm s minimal box line
    have q := (nat_least_prime_not_dvd_spec_and_bounds m hm).2.2.1
    have : 4*m ≤ 4*m^2 := by nlinarith
    omega
  push_neg at line
  obtain ⟨u,hu,v,hv,d⟩ := line
  let e : Fin 5 ≃ s.toFinset := (Finset.equivFinOfCardEq support).symm
  let P : Fin 5 → ℤ×ℤ := fun i => (e i).val
  let c : Fin 5 → ℕ := fun i => s.count (P i)
  have mem (i) : P i ∈ s := Multiset.mem_toFinset.mp (e i).property
  have orig : s=∑ i,Multiset.replicate (c i) (P i) := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq s]
    rw [← Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,c,P] using
      (e.sum_comp (fun p : s.toFinset => s.count p.val • ({p.val} : Multiset (ℤ×ℤ)))).symm
  obtain ⟨xx,yy,minimal'⟩ := planar_integer_counts_of_minimal_multiset P c s minimal orig
  let r := e.symm ⟨u,Multiset.mem_toFinset.mpr hu⟩
  let t := e.symm ⟨v,Multiset.mem_toFinset.mpr hv⟩
  have duv : davenport_det (P r) (P t) ≠ 0 := by simpa [P,r,t,davenport_det] using d
  have hh := planar_five_rank_two_atom_length_bound m hm P (Subtype.val_injective.comp e.injective)
    (fun i => box _ (mem i)) r t duv c (fun i => Multiset.count_pos.mpr (mem i)) ⟨xx,yy⟩
    (fun y hy bounds => minimal' y (fun i => (bounds i).1) (fun i => (bounds i).2) hy.1 hy.2)
  rw [orig];simpa [Multiset.card_sum] using hh
