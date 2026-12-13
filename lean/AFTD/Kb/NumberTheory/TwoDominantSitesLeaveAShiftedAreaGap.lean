import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_dominant_sites_leave_a_shifted_area_gap

Topic: elementary_number_theory   Node: 84d34a25188f

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. This auxiliary step concerns sequences with no a priori support bound.

Suppose the multiset consisting of X copies of a, Y copies of b and O is minimal zero-sum, with X,Y natural, all vectors integral, O lying in the square of positive natural radius m and a,b having first coordinates at least m/2 and at most −m/2 respectively. For any submultiset U of O and integers x,y with x a + y b + sum U = 0 and x+y greater than twice its cardinality, x+y minus twice its cardinality is at least X+Y minus twice the cardinality of O.
-/

open scoped BigOperators
namespace BoxShift
open Multiset
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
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


private theorem nonnegative {m : ℕ} {a b : ℤ×ℤ} (mp : 0< m)
    (ha : (m:ℤ)≤2*a.1) (hb : 2*b.1≤ -(m:ℤ))
    (U : Multiset (ℤ×ℤ)) (box : ∀ p∈U,p∈int_box_two m)
    (x y : ℤ) (e : x*a.1+y*b.1+U.sum.1=0) (big : 2*(U.card:ℤ)<x+y) :
    0<x ∧ 0<y:=by
  have h:=abs_le.mp (conc_sum U box).1
  have pos : (0:ℤ)< m:=by omega
  constructor
  · by_contra! no
    have l : 2*(U.card:ℤ)<y:=by omega
    linarith only [h.2,e,mul_nonpos_of_nonpos_of_nonneg no (by omega : 0≤a.1),
      mul_le_mul_of_nonneg_left hb (by omega : 0≤y),mul_lt_mul_of_pos_left l pos]
  · by_contra! no
    have l : 2*(U.card:ℤ)<x:=by omega
    linarith only [h.1,e,mul_nonneg_of_nonpos_of_nonpos no (by omega : b.1≤0),
      mul_le_mul_of_nonneg_left ha (by omega : 0≤x),mul_lt_mul_of_pos_left l pos]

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
end BoxShift
open Multiset

theorem two_dominant_sites_leave_a_shifted_area_gap
    (m X Y : ℕ) (mp : 0< m) (a b : ℤ×ℤ) (O : Multiset (ℤ×ℤ))
    (ha : (m:ℤ)≤2*a.1) (hb : 2*b.1≤ -(m:ℤ))
    (box : ∀ p∈O,p∈int_box_two m)
    (atom : multiset_is_minimal_zero_sum (Multiset.replicate X a+Multiset.replicate Y b+O)) :
    ∀ U≤O,∀ x y : ℤ,x*a.1+y*b.1+U.sum.1=0 → x*a.2+y*b.2+U.sum.2=0 →
       2*(U.card:ℤ)<x+y → (X:ℤ)+Y-2*O.card≤x+y-2*U.card := by
  intro U u x y ex ey h
  obtain ⟨xp,yp⟩:=BoxShift.nonnegative mp ha hb U (fun p hp=>box p (mem_of_le u hp)) x y ex h
  by_contra! bad
  obtain ⟨V,eq⟩:=Multiset.le_iff_exists_add.mp u
  have sub : V≤O:=by rw [eq];exact Multiset.le_add_left ..
  have l:=congrArg card eq;rw [card_add] at l
  have e:=congrArg Prod.fst atom.2.1
  rw [eq,sum_add,sum_add,sum_add,sum_replicate,sum_replicate] at e
  simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_zero] at e
  simp only [nsmul_eq_mul] at e
  obtain ⟨g,f⟩:=BoxShift.nonnegative mp ha hb V (fun p hp=>box p (mem_of_le sub hp))
    (X-x) (Y-y) (by linarith only [e,ex]) (by omega)
  exact BoxShift.avoid atom U u x y xp.le (by omega) yp.le (by omega) ex ey (by omega)
