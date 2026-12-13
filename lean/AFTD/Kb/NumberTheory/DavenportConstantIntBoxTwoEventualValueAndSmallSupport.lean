import AFTD.Prelude
import AFTD.Kb.NumberTheory.AlmostUnitCharacterPricesArePositiveAtALargeFrequentDeterminant
import AFTD.Kb.NumberTheory.NearSquareAtomsWithALargeFrequentDeterminantHaveAlmostUnitPrices
import AFTD.Kb.NumberTheory.OppositeDominantSitesAreRemovableInNearSquareAtoms
import AFTD.Kb.NumberTheory.NearSquareAtomsConcentrateOnTwoSitesOrHaveALargeFrequentDeterminant
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportConstant
import AFTD.Kb.NumberTheory.DavenportConstantIntBoxTwoGe
import AFTD.Kb.NumberTheory.DavenportBoxPrimitiveTriangleBound
import AFTD.Kb.NumberTheory.PlanarNearSignedGapImpliesRetainedTriangleCoarsening
import AFTD.Kb.NumberTheory.PlanarBoxLengthBoundFromTwoRemovableIntervals
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.V

/-!
# davenport_constant_int_box_two_eventual_value_and_small_support

Topic: elementary_number_theory   Node: 8d42b458d861

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 gives the sharp three-site value and the asymptotic lower bound for unrestricted support.

There is a natural threshold N such that for every integer square of radius m at least N, the Davenport constant is exactly 4m²−q(m), where q(m) is the smallest prime not dividing m. Every minimal zero-sum multiset attaining this value has at most three distinct terms.
-/

namespace LargeBox
open Multiset
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000
private abbrev Pt := ℤ×ℤ
private def sharp (S : Multiset Pt) (m : ℕ) :=
  S.card≤4*m^2-nat_least_prime_not_dvd m ∧
    (S.card=4*m^2-nat_least_prime_not_dvd m → S.toFinset.card≤3)
private def gap (a b : Pt) (O : Multiset Pt) (L : ℕ) :=
  ∀ U≤O,∀ x y : ℤ,x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 →
     0<x+y+U.card → (L:ℤ)≤x+y+U.card
private theorem two {S : Multiset (ℤ×ℤ)} {p q : ℤ×ℤ} (ne : p≠q) {x y : ℕ}
    (a : x≤S.count p) (b : y≤S.count q) :
    replicate x p+replicate y q≤S:=by
  rw [Multiset.le_iff_count]
  intro r;rw [count_add,count_replicate,count_replicate]
  by_cases e : p=r
  · subst r;simpa [ne.symm] using a
  by_cases h : q=r
  · subst r;simpa [ne] using b
  simp [e,h]

private theorem neg_sum (O : Multiset (ℤ×ℤ)) :
    (O.map Neg.neg).sum= -O.sum := by
  induction O using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,neg_add]

variable {S O : Multiset Pt} {a b : Pt} {m X Y : ℕ}
private theorem sum_large (u v k : Pt → ℕ) (p : Pt) (zero : u p=0 ∧ v p=0 ∧ k p=1)
    (T : Multiset Pt) (cost : ∀ z∈T,z≠p → 2≤u z+v z+k z) :
    T.card≤(T.map u).sum+(T.map v).sum+(T.map k).sum ∧
      ∀ z∈T,z≠p → T.card<(T.map u).sum+(T.map v).sum+(T.map k).sum:=by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons q T ih =>
    obtain ⟨l,f⟩:=ih (fun z hz=>cost z (mem_cons_of_mem hz))
    have g:=cost q (mem_cons_self ..)
    have x : 1≤u q+v q+k q:=by by_cases e : q=p;subst q;omega;have:=g e;omega
    simp only [map_cons,sum_cons,card_cons,mem_cons]
    refine ⟨by omega,?_⟩
    rintro z (rfl|hz) ne
    · have:=g ne;omega
    · have:=f z hz ne;omega

private theorem conclude (hm : 2≤ m) (atom : multiset_is_minimal_zero_sum S)
    (box : ∀ p∈S,p∈int_box_two m) (near : 4*m^2≤S.card+2*m)
    (ha : a∈S) (hb : b∈S) (d : 0<davenport_det a b)
    (free : ∀ O,S=replicate (S.count a) a+replicate (S.count b) b+O →
      (∀ p∈O,p∈int_box_two m) → gap a b O S.card) :
    sharp S m:=by
  have ne : a≠b:=by rintro rfl;unfold davenport_det at d;linarith
  obtain ⟨T,h⟩:=Multiset.le_iff_exists_add.mp (two ne (le_refl (S.count a)) (le_refl (S.count b)))
  have ts : T≤S:=by rw [h];exact Multiset.le_add_left ..
  have tb (p) (hp : p∈T) : p∈int_box_two m:=box p (mem_of_le ts hp)
  have e:=atom.2.1
  conv at e=>lhs;rw [h,sum_add,sum_add,sum_replicate,sum_replicate]
  have f:=congrArg Prod.fst e;have g:=congrArg Prod.snd e
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,Prod.smul_snd] at f g
  simp only [nsmul_eq_mul] at f g
  have card:=congrArg Multiset.card h
  rw [card_add,card_add,card_replicate,card_replicate] at card
  have l : (S.count a:ℤ)+S.count b+T.card=S.card:=by omega
  have y:=free T h tb
  have le:=planar_box_length_bound_from_two_removable_intervals m hm a b (box _ ha) (box _ hb) T tb
    _ rfl d _ _ _ f g l y
  refine ⟨by exact_mod_cast le,?_⟩
  intro eq
  by_contra! large
  have others (z) (hz : z∈T) : z≠a ∧ z≠b ∧ z≠0:=by
    have cnt:=count_pos.mpr hz
    refine ⟨?_,?_,?_⟩
    · rintro rfl;have ca:=congrArg (count z) h;simp [count_replicate] at ca;omega
    · rintro rfl;have cb:=congrArg (count z) h;simp [count_replicate] at cb;omega
    rintro rfl
    have full:=congrArg Multiset.card (atom.2.2 {0} ((singleton_le.mpr hz).trans ts) (by simp) (by simp))
    rw [card_singleton] at full;nlinarith
  have distinct (p) (hp : p∈T) : ∃ z∈T,z≠p:=by
    by_contra! bad
    have sub : S.toFinset⊆({a,b,p} : Finset Pt):=by
      intro x hx
      have mem:=mem_toFinset.mp hx
      rw [h] at mem
      rcases mem_add.mp mem with t|t
      · rcases mem_add.mp t with t|t
        · simp [(mem_replicate.mp t).2]
        · simp [(mem_replicate.mp t).2]
      · simp [bad _ t]
    have z:=Finset.card_le_card sub
    have u:=Finset.card_insert_le a ({b,p} : Finset Pt)
    have v:=Finset.card_insert_le b ({p} : Finset Pt)
    rw [Finset.card_singleton] at v
    omega
  have long : 4*(m:ℤ)^2-2*m≤S.card:=by
    have j : 4*(m:ℤ)^2≤S.card+2*(m:ℤ):=by exact_mod_cast near
    omega
  obtain ⟨p,hp,wt,pa,pb,u,v,k,_,cu,cv,ck,z,cost⟩:=
    planar_near_signed_gap_implies_retained_triangle_coarsening m hm a b (box _ ha) (box _ hb)
      T tb others distinct _ rfl d _ _ _ f g l y long
  obtain ⟨q,hq,pq⟩:=distinct p hp
  have inc:=(sum_large u v k p z T (fun x hx nx=>(cost x hx nx).1)).2 q hq pq
  have cap:=davenport_box_primitive_triangle_bound m hm a b p (box _ ha) (box _ hb) (tb _ hp)
    (Or.inl ⟨pa,pb,d⟩)
  unfold davenport_triangle_weight at wt
  rw [wt,Nat.div_one] at cap
  omega
end LargeBox

namespace LargeBox
open Multiset
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
variable {S O : Multiset Pt} {a b : Pt} {m X Y : ℕ}
private theorem flip (atom : multiset_is_minimal_zero_sum S) :
    multiset_is_minimal_zero_sum (S.map Neg.neg):=by
  refine ⟨by simpa using atom.1,by rw [neg_sum,atom.2.1,neg_zero],?_⟩
  intro V v n z
  obtain ⟨T,ts,rfl⟩:=submultiset_lifts_through_map Neg.neg S V v
  rw [neg_sum,neg_eq_zero] at z
  rw [atom.2.2 T ts (by intro h;apply n;rw [h,map_zero]) z]

private theorem mirror (p : Pt) (hp : p∈int_box_two m) : -p∈int_box_two m:=by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc,Prod.fst_neg,Prod.snd_neg] at *
  omega

private theorem opposite (ml : 10000≤ m)
    (atom : multiset_is_minimal_zero_sum S) (box : ∀ p∈S,p∈int_box_two m)
    (near : 4*m^2≤S.card+2*m)
    (ha : a∈S) (hb : b∈S) (ca : 5≤S.count a) (cb : 5≤S.count b)
    (d : 0<davenport_det a b) (wide : 3*(m:ℤ)<2*|a.1-b.1|)
    (few : 100000*S.card≤ m^2+100000*(S.count a+S.count b)) : sharp S m:=by
  apply conclude (by omega) atom box near ha hb d
  intro O eq rest
  let X:=S.count a
  let Y:=S.count b
  have h : S.card=X+Y+O.card:=by
    simpa only [card_add,card_replicate,X,Y] using congrArg Multiset.card eq
  have small : 100000*O.card≤ m^2:=by dsimp [X,Y] at h;omega
  have len : 4*m^2≤X+Y+O.card+2*m:=by omega
  have ka:=box _ ha;have kb:=box _ hb
  have bounds (p) (hp : p∈int_box_two m) : -(m:ℤ)≤p.1 ∧ p.1≤ m:=by
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hp;exact hp.1
  have ba:=bounds a ka;have bb:=bounds b kb
  rw [abs_eq_max_neg] at wide
  intro U us x y ex ey pos
  rw [h,Nat.cast_add,Nat.cast_add]
  have at' : multiset_is_minimal_zero_sum (replicate X a+replicate Y b+O):=eq ▸ atom
  by_cases ord : b.1<a.1
  · exact (opposite_dominant_sites_are_removable_in_near_square_atoms m X Y ml ca cb a b O ka kb
      (by omega) (by omega) d rest small len at' U us x y ex ey).resolve_left pos.not_ge
  have other := flip at'
  rw [Multiset.map_add,Multiset.map_add,map_replicate,map_replicate] at other
  have test:=opposite_dominant_sites_are_removable_in_near_square_atoms m X Y ml ca cb (-a) (-b)
    (O.map Neg.neg) (mirror a ka) (mirror b kb)
    (by rw [Prod.fst_neg];omega) (by rw [Prod.fst_neg];omega)
    (by simpa [davenport_det] using d)
    (by intro p hp;obtain ⟨q,hq,rfl⟩:=mem_map.mp hp;exact mirror q (rest _ hq))
    (by simpa using small) (by simpa using len) other (U.map Neg.neg) (map_le_map us) x y
    (by rw [neg_sum,Prod.fst_neg,Prod.fst_neg,Prod.fst_neg];linarith only [ex])
    (by rw [neg_sum,Prod.snd_neg,Prod.snd_neg,Prod.snd_neg];linarith only [ey])
  rw [card_map,card_map] at test
  exact test.resolve_left pos.not_ge
end LargeBox

namespace LargeBox
open Multiset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {S O : Multiset Pt} {a b : Pt} {m X Y : ℕ}
private theorem cmod (W u v : ℤ) (r : Pt → ℤ) (U : Multiset Pt)
    (h : ∀ p∈U,W∣r p-(u*p.1+v*p.2)) :
    W∣(U.map r).sum-(u*U.sum.1+v*U.sum.2):=by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons p U ih =>
    rw [map_cons,sum_cons,sum_cons,Prod.fst_add,Prod.snd_add]
    rw [show r p+(U.map r).sum-(u*(p.1+U.sum.1)+v*(p.2+U.sum.2))=
      (r p-(u*p.1+v*p.2))+((U.map r).sum-(u*U.sum.1+v*U.sum.2)) by ring]
    exact dvd_add (h p (mem_cons_self ..)) (ih (fun q hq=>h q (mem_cons_of_mem hq)))

private theorem total_le (U : Multiset Pt) (r : Pt → ℤ) (pos : ∀ p∈U,0<r p) :
    (U.card:ℤ)≤(U.map r).sum:=by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons p U ih =>
    have l:=ih (fun q hq=>pos q (mem_cons_of_mem hq))
    have h:=pos p (mem_cons_self ..)
    rw [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one];omega

private theorem signed (hm : 2≤ m)
    (atom : multiset_is_minimal_zero_sum S) (box : ∀ p∈S,p∈int_box_two m)
    (near : 4*m^2≤S.card+2*m)
    (ha : a∈S) (hb : b∈S) (d : 0<davenport_det a b)
    (W u v : ℤ) (r : Pt → ℤ) (wp : 0<W) (h : ∀ p∈S,W∣r p-(u*p.1+v*p.2))
    (sum : (S.map r).sum=W) (pos : ∀ p∈S,0<r p)
    (ra : r a=1) (rb : r b=1) : sharp S m:=by
  apply conclude hm atom box near ha hb d
  intro O eq _ U us x y ex ey pl
  have os : O≤S:=by rw [eq];exact Multiset.le_add_left ..
  have dv : W∣x+y+(U.map r).sum:=by
    have l:=h a ha;rw [ra] at l
    have k:=h b hb;rw [rb] at k
    have g:=cmod W u v r U (fun p hp=>h p (mem_of_le (us.trans os) hp))
    have e : x+y+(U.map r).sum=x*(1-(u*a.1+v*a.2))+y*(1-(u*b.1+v*b.2))+
        ((U.map r).sum-(u*U.sum.1+v*U.sum.2)):=by linear_combination u*ex+v*ey
    rw [e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_right k _)) g
  have le:=total_le U r (fun p hp=>pos p (mem_of_le (us.trans os) hp))
  obtain ⟨k,e⟩:=dv
  have kp : 0<k:=pos_of_mul_pos_right (by rw [←e];omega : 0<W*k) wp.le
  have lower:=mul_le_mul_of_nonneg_left (show 1≤k by omega) wp.le
  obtain ⟨V,t⟩:=Multiset.le_iff_exists_add.mp us
  have vo : V≤O:=by rw [t];exact Multiset.le_add_left ..
  have l:=total_le V r (fun p hp=>pos p (mem_of_le (vo.trans os) hp))
  have len:=congrArg card eq
  rw [t,card_add,card_add,card_add,card_replicate,card_replicate] at len
  conv at sum=>lhs;rw [eq,t,Multiset.map_add,Multiset.map_add,Multiset.map_add,
    map_replicate,map_replicate,sum_add,sum_add,sum_add,sum_replicate,sum_replicate,ra,rb,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_one]
  omega

private theorem one_price (S : Multiset Pt) (r : Pt → ℤ) (a : Pt)
    (big : (S.map (fun p=>|r p-1|)).sum<S.count a) : r a=1:=by
  by_contra bad
  suffices ∀ T : Multiset Pt,(T.count a:ℤ)≤(T.map (fun p=>|r p-1|)).sum from big.not_ge (this _)
  intro T
  induction T using Multiset.induction_on with
  | empty => simp
  | cons p T ih =>
    rw [count_cons,map_cons,sum_cons]
    by_cases e : p=a
    · subst p;simp only [↓reduceIte,Nat.cast_add,Nat.cast_one];have:=neg_le_abs (r a-1);have:=le_abs_self (r a-1);omega
    simp only [if_neg e,if_neg (Ne.symm e),add_zero];have:=abs_nonneg (r p-1);omega

private theorem pointwise :
    ∃ N : ℕ,∀ m≥N,∀ S : Multiset Pt,(∀ p∈S,p∈int_box_two m) →
      multiset_is_minimal_zero_sum S → sharp S m:=by
  obtain ⟨δ,dp,I,give⟩:=near_square_atoms_concentrate_on_two_sites_or_have_a_large_frequent_determinant
  obtain ⟨ε,ep,J,price⟩:=almost_unit_character_prices_are_positive_at_a_large_frequent_determinant δ dp
  let α:=min ε (δ/2)
  have ap : 0<α:=by dsimp [α];positivity
  obtain ⟨K,work⟩:=near_square_atoms_with_a_large_frequent_determinant_have_almost_unit_prices δ α dp ap
  refine ⟨I+J+K+10000,?_⟩
  intro m hm S box atom
  have ml : 10000≤ m:=by omega
  by_cases near : 4*m^2≤S.card+2*m
  · rcases give m (by omega) S atom box near with ⟨a,ha,b,hb,ca,cb,d,wide,few⟩|large
    · rcases d.lt_or_gt with neg|pos
      · exact opposite ml atom box near hb ha cb ca
          (by unfold davenport_det at *;linarith only [neg]) (by rw [abs_sub_comm];exact wide)
          (by rw [add_comm (S.count b)];exact few)
      exact opposite ml atom box near ha hb ca cb pos wide few
    obtain ⟨W,u,v,r,wp,wu,h,tot,err⟩:=work m (by omega) S atom box near large
    have pos:=price m (by omega) S atom box near large W u v r wp wu h tot
      (err.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)))
    obtain ⟨a,ha,b,hb,ca,cb,d⟩:=large
    have area : 0<δ*(m:ℚ)^2:=by positivity
    have low:=err.trans_lt (mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (show α≤δ/2 from min_le_right ..) (by linarith : δ/2<δ)) (sq_pos_of_pos (by positivity)))
    have pa:=one_price S r a (by exact_mod_cast low.trans_le ca)
    have pb:=one_price S r b (by exact_mod_cast low.trans_le cb)
    have ne : davenport_det a b≠0:=by exact_mod_cast abs_pos.mp (area.trans_le d)
    rcases ne.lt_or_gt with neg|gt
    · exact signed (by omega) atom box near hb ha (by unfold davenport_det at *;linarith only [neg])
        W u v r wp h tot pos pb pa
    exact signed (by omega) atom box near ha hb gt W u v r wp h tot pos pa pb
  have q:=(nat_least_prime_not_dvd_spec_and_bounds m (by omega)).2.2.1
  unfold sharp;omega
end LargeBox

theorem davenport_constant_int_box_two_eventual_value_and_small_support
    : ∃ N : ℕ,∀ m≥N,davenport_constant (↑(int_box_two m) : Set (ℤ × ℤ)) =
        ((4 * m ^ 2 - nat_least_prime_not_dvd m : ℕ) : ℕ∞) ∧
      ∀ s : Multiset (ℤ × ℤ), (∀ x ∈ s, x ∈ int_box_two m) → multiset_is_minimal_zero_sum s →
        (Multiset.card s : ℕ∞) = davenport_constant (↑(int_box_two m) : Set (ℤ × ℤ)) →
        s.toFinset.card≤3 := by
  obtain ⟨N,work⟩:=LargeBox.pointwise
  refine ⟨N+2,?_⟩
  intro m hm
  have eq : davenport_constant (↑(int_box_two m) : Set (ℤ × ℤ)) =
        ((4 * m ^ 2 - nat_least_prime_not_dvd m : ℕ) : ℕ∞):=by
    apply le_antisymm _ (davenport_constant_int_box_two_ge m (by omega))
    apply sSup_le
    rintro n ⟨S,h,a,rfl⟩
    exact_mod_cast (work m (by omega) S h a).1
  refine ⟨eq,?_⟩
  intro S box atom max
  rw [eq] at max
  exact (work m (by omega) S box atom).2 (by exact_mod_cast max)
