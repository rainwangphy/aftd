import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_three_purchase_lists

Topic: social_choice   Node: c4cf3bed88df

Provenance: helper lemma. IN-3506, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Budget step towards ejr_adaptive_high_purchases. Uses the three continuations tested after 91517. It leaves the choice of lists open.

For natural n,a,t with t≥4 let S be a set of voters among n, D and J disjoint subsets, and F a family of voter sets. Let M,Q,P,R be lists in F with local multiplicities m,q,p,r. On S give D two initial hits, J one and the rest zero, writing b for the initial count. Suppose m≤1 and m=1 rules out b=1. On marked voters (m=1), require q=p=r=0 if b=2 and otherwise 2q+p≤2, q+r≤1, p+r≤2. On unmarked voters with b=2 require 2q+p≤t, strictly if p>0, and q+r<t. Else require 2q+p+b≤t+1 and q+r+b≤t+1. Each of M,Q must satisfy (t+1)n times its length at most ta times its incidence count on S. Assign each voter weight t on marks and D, and elsewhere t−1, also allowing t where 2(q+p) and 2(q+r) are both at most t. For each of P,R require tn times its length at most a times its weighted incidence count on S. Suppose each of the three lists (t−1)M+2Q+P, tM+Q+R and (t+1)M+R gives each member of F a voter with at least t+1 total hits including the initial ones. Then some list in F containing every mark does so with n times its length plus a times the total size of D and J at most a times the sum over S of hits truncated at t.
-/

namespace EJRThree
open Finset
set_option maxHeartbeats 1800000
variable {n a t : ℕ}
abbrev Blocks (n : ℕ) := List (Finset (Fin n))
def deg (L : Blocks n) (i : Fin n) := (L.filter fun H => decide (i ∈ H)).length
def start (D J : Finset (Fin n)) (i : Fin n) :=
  if i ∈ D then 2 else if i ∈ J then 1 else 0
def copies (L : Blocks n) : ℕ → Blocks n
  | 0 => []
  | w+1 => L ++ copies L w

lemma plus (K L : Blocks n) (i : Fin n) : deg (K++L) i = deg K i + deg L i := by
  simp [deg]
lemma often (L : Blocks n) (t : ℕ) (i : Fin n) : deg (copies L t) i = t * deg L i := by
  induction t with
  | zero => simp [copies,deg]
  | succ t ih => rw [copies,plus,ih,Nat.succ_mul,add_comm]
lemma long (L : Blocks n) (t : ℕ) : (copies L t).length = t * L.length := by
  induction t with
  | zero => simp [copies]
  | succ t ih => rw [copies,List.length_append,ih,Nat.succ_mul,add_comm]
lemma mem (L : Blocks n) (t : ℕ) (H : Finset (Fin n)) :
    H ∈ copies L t ↔ 0 < t ∧ H ∈ L := by
  induction t with
  | zero => simp [copies]
  | succ t ih => rw [copies,List.mem_append,ih]; simp

def good (t m b q p r : ℕ) :=
  if m = 1 then
    if b = 2 then q+p+r=0 else 2*q+p≤2 ∧ q+r≤1 ∧ p+r≤2
  else if b = 2 then
    2*q+p≤t ∧ (p=0 ∨ 2*q+p<t) ∧ q+r<t
  else 2*q+p+b≤t+1 ∧ q+r+b≤t+1

def payout (t b x : ℕ) := min t (b+x)
def lhs (t m b q p r c : ℕ) :=
  (if b=0 then 0 else t*(t+4)) + t*t*(t+2)*m + 2*t*t*q + c*(t*p+4*r)
def rhs (t m b q p r : ℕ) :=
  t * (t*payout t b ((t-1)*m+2*q+p) + 2*payout t b (t*m+q+r) +
    2*payout t b ((t+1)*m+r))

lemma marked (ht : 4 ≤ t) (b q p r : ℕ) (hb : b=0 ∨ b=2)
    (h : good t 1 b q p r) : lhs t 1 b q p r t ≤ rhs t 1 b q p r := by
  rcases hb with rfl|rfl
  · simp only [good,if_true,show (0:ℕ)≠2 by decide,if_false] at h
    simp only [lhs,rhs,payout,if_true,mul_one,zero_add]
    have b1 : min t (t+q+r) = t := min_eq_left (by omega)
    have b2 : min t (t+1+r) = t := min_eq_left (by omega)
    rw [b1,b2]
    by_cases a : q+p=0
    · have qq : q=0 := by omega
      have pp : p=0 := by omega
      rw [qq,pp,min_eq_right (by omega)]
      nlinarith [Nat.mul_le_mul_left t (show 4*r≤t by omega),
        congrArg (fun j : ℕ => t*t*j) (show t-1+1=t by omega)]
    rw [min_eq_left (by omega)]
    have u : 2*t*q+t*p+4*r≤2*t := by
      by_cases l : r=0
      · nlinarith [Nat.mul_le_mul_left t (show 2*q+p≤2 by omega)]
      have z : q=0 ∧ p≤1 ∧ r=1 := by omega
      nlinarith [z.1,z.2.2,Nat.mul_le_mul_left t z.2.1]
    linarith only [Nat.mul_le_mul_left t u]
  · simp [good] at h
    have eq : q=0 ∧ p=0 ∧ r=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl⟩
    have bound : t-1+1=t := by omega
    simp only [lhs,rhs,payout,show (2:ℕ)≠0 by decide,if_false]
    rw [min_eq_left (by omega),min_eq_left (by omega),min_eq_left (by omega)]
    nlinarith

lemma seed (ht : 4 ≤ t) (q p r : ℕ) (h : good t 0 2 q p r) :
    lhs t 0 2 q p r t ≤ rhs t 0 2 q p r := by
  simp [good] at h
  have u : 1+q+r ≤ min t (2+(t*0+q+r)) := by omega
  have v : 1+r ≤ min t (2+((t+1)*0+r)) := by omega
  have w : t + 2*(t-1)*q + t*p ≤ t * min t (2+((t-1)*0+2*q+p)) := by
    rcases le_or_gt (2*q+p+1) t with s|s
    · have a := Nat.mul_le_mul_left t (show 1+2*q+p ≤ min t (2+((t-1)*0+2*q+p)) by omega)
      nlinarith [Nat.mul_le_mul_right q (show t-1 ≤ t by omega)]
    have pp : p=0 := by omega
    have tt : t-1+1=t := by omega
    have qq : 2*q=t := by omega
    rw [pp,min_eq_left (by omega)]
    nlinarith [congrArg (fun j : ℕ => (t-1)*j) qq]
  simp only [lhs,rhs,payout,show (2:ℕ)≠0 by decide,if_false]
  have qq : (t-1)*q + q = t*q := by nlinarith [congrArg (fun j : ℕ => j*q) (show t-1+1=t by omega)]
  linarith only [Nat.mul_le_mul_left t u,Nat.mul_le_mul_left t v,Nat.mul_le_mul_left t w,
    congrArg (fun j : ℕ => t*j) qq]

lemma low (ht : 4 ≤ t) (b q p r c : ℕ) (hb : b≤1) (h : good t 0 b q p r)
    (hc : c=t-1 ∨ (c=t ∧ 2*(q+p)≤t ∧ 2*(q+r)≤t)) :
    lhs t 0 b q p r c ≤ rhs t 0 b q p r := by
  have ne : b≠2 := by omega
  simp [good,ne] at h
  have w : t*b + (t-1)*(2*q+p) ≤ t*min t (b+(2*q+p)) := by
    rw [mul_min_of_nonneg _ _ (Nat.zero_le t)]
    apply le_min
    · have l := Nat.mul_le_mul_left (t-1) (show 2*q+p+b≤t+1 by omega)
      have s : (t-1)+1=t := by omega
      nlinarith [congrArg (fun j : ℕ => j*(t+1)) s,congrArg (fun j : ℕ => j*b) s]
    nlinarith [Nat.mul_le_mul_right (2*q+p) (show t-1≤t by omega)]
  have z : t*(2*b+q)+2*(t-1)*r ≤ t*(min t (b+(q+r))+min t (b+r)) := by
    have rr : (t-1)*r+r=t*r := by nlinarith [congrArg (fun j : ℕ => j*r) (show t-1+1=t by omega)]
    by_cases x : b+q+r≤t
    · rw [min_eq_right (by omega),min_eq_right (by omega)]
      nlinarith
    by_cases y : b+r≤t
    · rw [min_eq_left (by omega),min_eq_right (by omega)]
      have eq : b+q+r=t+1 := by omega
      have m := congrArg (fun j : ℕ => j*t) eq
      have z : t≤2*r := by omega
      nlinarith
    rw [min_eq_left (by omega),min_eq_left (by omega)]
    have eq : b+r=t+1 := by omega
    have m := congrArg (fun j : ℕ => j*t) eq
    have z : q=0 := by omega
    subst q
    nlinarith
  have w' : t*b + (t-1)*(2*q) + c*p ≤ t*min t (b+(2*q+p)) := by
    by_cases l : c=t-1 ∨ p=0
    · rcases l with u|u
      · rw [u]; linarith only [w]
      rw [u] at w ⊢; linarith only [w]
    have k : 2*(q+p)≤t ∧ c=t := by omega
    rw [k.2,min_eq_right (by omega)]
    nlinarith [Nat.mul_le_mul_right q (show t-1≤t by omega)]
  have z' : t*(2*b+q)+2*c*r ≤ t*(min t (b+(q+r))+min t (b+r)) := by
    rcases hc with u|⟨u,_,v⟩
    · rw [u]; exact z
    rw [u,min_eq_right (by omega),min_eq_right (by omega)]
    exact le_of_eq (by ring)
  have f : (if b=0 then 0 else t*(t+4)) = t*(t+4)*b := by
    rcases show b=0 ∨ b=1 by omega with rfl|rfl <;> simp
  simp only [lhs,rhs,payout,f,mul_zero,zero_add]
  have m := congrArg (fun j : ℕ => j*q*t) (show t-1+1=t by omega)
  linarith only [Nat.mul_le_mul_left t w',z',m]

variable {D J S : Finset (Fin n)} {M Q P R : Blocks n}
def permitted (t m b q p r c : ℕ) :=
  if m=1 ∨ b=2 then c=t else c=t-1 ∨ (c=t ∧ 2*(q+p)≤t ∧ 2*(q+r)≤t)
def claim (S : Finset (Fin n)) (a t : ℕ) (L : Blocks n) :=
  (t+1)*L.length*n ≤ t*(∑ i ∈ S, deg L i)*a
def pay (S : Finset (Fin n)) (c : Fin n → ℕ) (L : Blocks n) (a t : ℕ) :=
  t*L.length*n ≤ (∑ i ∈ S, c i*deg L i)*a
def bill (S D J : Finset (Fin n)) (a t : ℕ) (L : Blocks n) :=
  L.length*n + (D.card+J.card)*a ≤ ∑ i ∈ S, payout t (start D J i) (deg L i)*a

lemma draw (ht : 4≤t) (m b q p r c : ℕ) (hm : m≤1) (hb : b≤2)
    (notone : m=1 → b≠1) (h : good t m b q p r) (hc : permitted t m b q p r c) :
    lhs t m b q p r c ≤ rhs t m b q p r := by
  unfold permitted at hc
  by_cases w : m=1
  · subst m
    rw [if_pos (by omega)] at hc
    rw [hc]
    exact marked ht b q p r (by omega) h
  have z : m=0 := by omega
  subst m
  by_cases d : b=2
  · subst b
    rw [if_pos (by omega)] at hc
    rw [hc]
    exact seed ht q p r h
  rw [if_neg (by omega)] at hc
  exact low ht b q p r c (by omega) h hc

lemma burden (ds : D ⊆ S) (js : J ⊆ S) (dj : Disjoint D J) (t : ℕ) :
    (∑ i ∈ S, if start D J i=0 then 0 else t*(t+4)) =
      t*(t+4)*(D.card+J.card) := by
  have f (i : Fin n) :
      (if start D J i=0 then 0 else t*(t+4)) =
        if i ∈ D ∪ J then t*(t+4) else 0 := by
    by_cases x : i ∈ D <;> by_cases y : i ∈ J <;> simp [start,x,y]
  have e : S.filter (fun i => i ∈ D ∪ J) = D ∪ J := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨union_subset ds js h,h⟩⟩
  simp_rw [f]
  rw [← sum_filter,e,sum_const,smul_eq_mul,card_union_of_disjoint dj,mul_comm]

def first (t : ℕ) (M Q P : Blocks n) := copies M (t-1) ++ Q ++ Q ++ P
def second (t : ℕ) (M Q R : Blocks n) := copies M t ++ Q ++ R
def third (t : ℕ) (M R : Blocks n) := copies M (t+1) ++ R

lemma choose (ht : 4≤t) (ds : D ⊆ S) (js : J ⊆ S) (dj : Disjoint D J)
    (c : Fin n → ℕ) (m : claim S a t M) (q : claim S a t Q) (p : pay S c P a t) (r : pay S c R a t)
    (cfg : ∀ i ∈ S, deg M i ≤ 1 ∧ (deg M i = 1 → start D J i ≠ 1) ∧
      good t (deg M i) (start D J i) (deg Q i) (deg P i) (deg R i) ∧
      permitted t (deg M i) (start D J i) (deg Q i) (deg P i) (deg R i) (c i)) :
    bill S D J a t (first t M Q P) ∨ bill S D J a t (second t M Q R) ∨
      bill S D J a t (third t M R) := by
  have h := sum_le_sum (s:=S) (fun i hi => draw ht _ _ _ _ _ _ (cfg i hi).1
    (by unfold start; split_ifs <;> omega) (cfg i hi).2.1 (cfg i hi).2.2.1 (cfg i hi).2.2.2)
  have split (b c d : ℕ) : b*(t*c+4*d)= t*(b*c)+4*(b*d) := by ring
  simp only [lhs,rhs,split,sum_add_distrib,← mul_sum,burden ds js dj t] at h
  unfold claim at m q
  unfold pay at p r
  unfold bill first second third
  simp only [List.length_append,long,plus,often,← sum_mul]
  have twice (i : Fin n) : (t-1)*deg M i+deg Q i+deg Q i = (t-1)*deg M i+2*deg Q i := by ring
  simp_rw [twice]
  have ht' : t-1+1=t := by omega
  by_contra! bad
  obtain ⟨badA,badB,badC⟩ := bad
  have bb := Nat.mul_lt_mul_of_pos_left badA (show 0<t*t by positivity)
  have bc := Nat.mul_lt_mul_of_pos_left badB (show 0<2*t by positivity)
  have bd := Nat.mul_lt_mul_of_pos_left badC (show 0<2*t by positivity)
  have correction := congrArg (fun u : ℕ => t*t*u*M.length*n) ht'
  linarith only [bb,bc,bd,correction,Nat.mul_le_mul_right a h,
    Nat.mul_le_mul_left (t*(t+2)) m,Nat.mul_le_mul_left (2*t) q,
    Nat.mul_le_mul_left t p,Nat.mul_le_mul_left 4 r]

def meets (F : Finset (Finset (Fin n))) (D J : Finset (Fin n)) (t : ℕ) (L : Blocks n) :=
  ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ start D J i + deg L i
def inside (F : Finset (Finset (Fin n))) (L : Blocks n) := ∀ G ∈ L, G ∈ F

end EJRThree

open EJRThree Finset

theorem ejr_three_purchase_lists {n a t : ℕ} (ht : 4≤t)
    (S D J : Finset (Fin n)) (F : Finset (Finset (Fin n))) (M Q P R : Blocks n)
    (ds : D ⊆ S) (js : J ⊆ S) (dj : Disjoint D J)
    (ma : inside F M) (qa : inside F Q) (pa : inside F P) (ra : inside F R)
    (c : Fin n → ℕ) (m : claim S a t M) (q : claim S a t Q) (p : pay S c P a t) (r : pay S c R a t)
    (cfg : ∀ i ∈ S, deg M i ≤ 1 ∧ (deg M i = 1 → start D J i ≠ 1) ∧
      good t (deg M i) (start D J i) (deg Q i) (deg P i) (deg R i) ∧
      permitted t (deg M i) (start D J i) (deg Q i) (deg P i) (deg R i) (c i))
    (x : meets F D J t (first t M Q P)) (y : meets F D J t (second t M Q R))
    (z : meets F D J t (third t M R)) :
    ∃ L : List (Finset (Fin n)), (∀ G ∈ L, G ∈ F) ∧ (∀ G ∈ M, G ∈ L) ∧
      let v := fun i => (if i ∈ D then 2 else if i ∈ J then 1 else 0) +
        (L.filter fun G => decide (i ∈ G)).length
      L.length*n + (D.card+J.card)*a ≤ ∑ i ∈ S, min t (v i)*a ∧
      ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ v i := by
  rcases EJRThree.choose ht ds js dj c m q p r cfg with w|w|w
  · refine ⟨first t M Q P,?_,?_,w,x⟩
    · intro G h
      simp only [first,List.mem_append,EJRThree.mem] at h
      rcases h with ((⟨_,u⟩|u)|u)|u
      · exact ma G u
      · exact qa G u
      · exact qa G u
      · exact pa G u
    intro G h
    simp [first,EJRThree.mem,h,show 0<t-1 by omega]
  · refine ⟨second t M Q R,?_,?_,w,y⟩
    · intro G h
      simp only [second,List.mem_append,EJRThree.mem] at h
      rcases h with (⟨_,u⟩|u)|u
      · exact ma G u
      · exact qa G u
      · exact ra G u
    intro G h
    simp [second,EJRThree.mem,h,show 0<t by omega]
  refine ⟨third t M R,?_,?_,w,z⟩
  · intro G h
    simp only [third,List.mem_append,EJRThree.mem] at h
    rcases h with ⟨_,u⟩|u
    · exact ma G u
    exact ra G u
  intro G h
  simp [third,EJRThree.mem,h]
