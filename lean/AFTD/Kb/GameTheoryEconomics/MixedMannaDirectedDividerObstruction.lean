import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_directed_divider_obstruction

Topic: fair_division   Node: 652d95bc6e17

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Internal obstruction to a strengthening of ef1_po_mixed_manna_three_of_forward_cuts. Motivated by arXiv:2612.06515 §5.1 on ordinary pairwise maximin. The outsider may change bundles here.

Consider three agents and the directed comparisons i to j with outsider k given by the cyclic rotations of 0,1,2. For an allocation A, a challenge is any complete partition B giving k at least its utility at A. The benchmark of a challenge is the smaller of i’s values of the i and j parts at B. There are strictly positive additive valuations on nine items for which every A has a challenge in some direction with strictly positive benchmark and with i’s own value at A at most 86/87 times this benchmark. Some A gives the source at least 86/87 times every benchmark in all three directions. There are also nonnegative additive valuations on ten items, with some zero entry, for which both assertions hold with factor 175/176.
-/

namespace MannaChoices
open Finset MixedManna MannaBoundary
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000
abbrev I := Fin 3
abbrev Row (m : ℕ) := I → Fin m → ℤ
abbrev Owner (m : ℕ) := Fin m → I
variable {m : ℕ}

def arc (i j k : I) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1)

def blocked (a b : ℤ) (v : Fin 3 → Fin m → ℝ) :=
  ∀ A : Owner m, ∃ (i j k : I) (B : Owner m), arc i j k ∧
    value v A k k ≤ value v B k k ∧ 0 < min (value v B i i) (value v B i j) ∧
    (b : ℝ) * value v A i i ≤ (a : ℝ) * min (value v B i i) (value v B i j)

structure Box (m : ℕ) where
  i : I
  j : I
  k : I
  high : ℤ
  scale : ℤ
  den : ℤ
  cut : ℤ
  witness : Owner m

def pay (u : Row m) (A : Owner m) (i j : I) := ∑ x ∈ allocation_bundle A j, u i x

def good (a b : ℤ) (u : Row m) (p : Box m) : Bool := by
  let i := p.i
  let j := p.j
  let k := p.k
  exact decide (((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1)) ∧ p.scale = a ∧ p.den = b ∧ 0 < p.cut ∧ p.high ≤ pay u p.witness k k ∧
    p.cut ≤ pay u p.witness i i ∧ p.cut ≤ pay u p.witness i j)

def hit (ps : List (Box m)) (a : I → ℤ) : Bool :=
  ps.any fun p => decide (a p.k ≤ p.high ∧ p.den * a p.i ≤ p.scale * p.cut)

def lose (u : Row m) (a : I → ℤ) (x : Fin m) (j : I) : I → ℤ :=
  fun i => a i - if j = i then 0 else u i x

def walk (u : Row m) (ps : List (Box m)) : List (Fin m) → (I → ℤ) → Bool
  | [], a => hit ps a
  | x :: xs, a => hit ps a || (walk u ps xs (lose u a x 0) &&
      walk u ps xs (lose u a x 1) && walk u ps xs (lose u a x 2))

def cap (u : Row m) (A : Owner m) (l : List (Fin m)) (i : I) : ℤ :=
  ∑ x, if x ∈ l ∨ A x = i then u i x else 0

lemma step (u : Row m) (A : Owner m) (l : List (Fin m)) (x : Fin m) (hx : x ∉ l) :
    lose u (cap u A (x :: l)) x (A x) = cap u A l := by
  funext i
  have d (y : Fin m) :
      (if y ∈ x :: l ∨ A y = i then u i y else 0) =
      (if y ∈ l ∨ A y = i then u i y else 0) +
        (if y = x then (if A x = i then 0 else u i x) else 0) := by
    by_cases e : y = x
    · subst y
      by_cases a : A x = i <;> simp [a,hx]
    simp [e]
  simp only [lose,cap,d,sum_add_distrib,sum_ite_eq',mem_univ,if_true,add_sub_cancel_right]

lemma dominates (u : Row m) (A : Owner m) (l : List (Fin m)) (i : I)
    (pos : ∀ i x, 0 ≤ u i x) :
    pay u A i i ≤ cap u A l i := by
  simp only [pay,allocation_bundle,sum_filter,cap]
  apply sum_le_sum
  intro x _
  by_cases e : A x = i
  · simp [e]
  simp only [e,if_false]
  split
  · exact pos i x
  · exact le_rfl

lemma run (u : Row m) (ps : List (Box m)) (A : Owner m) (pos : ∀ i x, 0 ≤ u i x)
    (nz : ∀ p ∈ ps, 0 ≤ p.den) (l : List (Fin m)) (n : l.Nodup) (w : walk u ps l (cap u A l) = true) :
    hit ps (fun i => pay u A i i) = true := by
  have lower (s : List (Fin m)) (h : hit ps (cap u A s) = true) :
      hit ps (fun i => pay u A i i) = true := by
    simp only [hit,List.any_eq_true,decide_eq_true_eq] at h ⊢
    obtain ⟨p,hp,x,y⟩ := h
    exact ⟨p,hp,(dominates u A s p.k pos).trans x,(mul_le_mul_of_nonneg_left (dominates u A s p.i pos) (nz p hp)).trans y⟩
  induction l with
  | nil => exact lower [] w
  | cons x l ih =>
    obtain ⟨hx,nl⟩ := List.nodup_cons.mp n
    rw [walk,Bool.or_eq_true] at w
    rcases w with h|g
    · exact lower _ h
    apply ih nl
    rw [← step u A l x hx]
    simp only [Bool.and_eq_true] at g
    have c : A x = 0 ∨ A x = 1 ∨ A x = 2 :=
      (show ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 by decide) _
    rcases c with e|e|e
    · rw [e]; exact g.1.1
    · rw [e]; exact g.1.2
    · rw [e]; exact g.2

noncomputable def castRow (u : Row m) (i : I) (x : Fin m) : ℝ := u i x

lemma check (a b : ℤ) (na : 0 ≤ a) (nb : 0 ≤ b) (u : Row m) (ps : List (Box m)) (l : List (Fin m)) (pos : ∀ i x, 0 ≤ u i x)
    (n : l.Nodup) (full : ∀ x, x ∈ l)
    (ok : ps.all (good a b u) = true) (start : walk u ps l (fun i => ∑ x, u i x) = true) :
    blocked a b (castRow u) := by
  intro A
  have eq : cap u A l = (fun i => ∑ x, u i x) := by
    funext i
    simp [cap,full]
  rw [← eq] at start
  have dat (p : Box m) (h : p ∈ ps) := List.all_eq_true.mp ok p h
  simp only [good,decide_eq_true_eq] at dat
  have f := run u ps A pos (fun p hp => nb.trans (dat p hp).2.2.1.ge) l n start
  simp only [hit,List.any_eq_true,decide_eq_true_eq] at f
  obtain ⟨p,hp,x,y⟩ := f
  obtain ⟨ar,sa,db,pc,ph,pi,pj⟩ := dat p hp
  rw [sa,db] at y
  have low := le_min pi pj
  have cv (X : Owner m) (i j : I) : value (castRow u) X i j = (pay u X i j : ℝ) := by
    simp only [value,castRow,pay,Int.cast_sum]
  refine ⟨p.i,p.j,p.k,p.witness,ar,?_,?_,?_⟩
  · rw [cv,cv]
    exact_mod_cast x.trans ph
  · rw [cv,cv]
    exact_mod_cast pc.trans_le low
  · rw [cv,cv,cv]
    exact_mod_cast y.trans (mul_le_mul_of_nonneg_left low na)

def mimic (u : Row m) (i j : I) : Row m := fun s => if s = j then u i else u s

def boundBox (m : ℕ) (i : I) (x : ℤ) : Box m := ⟨i,i,i,x,1,1,x,fun _ => i⟩

def acceptable (v : Fin 3 → Fin m → ℝ) (a b : ℤ) (A : Owner m) :=
  ∀ (i j k : I) (B : Owner m), arc i j k → value v A k k ≤ value v B k k →
    (a : ℝ) * min (value v B i i) (value v B i j) ≤ (b : ℝ) * value v A i i

lemma judge (u : Row m) (i j k : I) (ij : i ≠ j) (kj : k ≠ j) (A : Owner m)
    (a b y : ℤ) (na : 0 ≤ a) (l : List (Fin m)) (B : Owner m)
    (pos : ∀ s x, 0 ≤ mimic u i j s x) (n : l.Nodup) (full : ∀ x, x ∈ l)
    (start : walk (mimic u i j) [boundBox m i y,boundBox m j y,boundBox m k (pay u A k k-1)]
      l (fun s => ∑ x, mimic u i j s x) = true)
    (lim : a * y ≤ b * pay u A i i)
    (bill : value (castRow u) A k k ≤ value (castRow u) B k k) :
    (a : ℝ) * min (value (castRow u) B i i) (value (castRow u) B i j) ≤
      (b : ℝ) * value (castRow u) A i i := by
  let r := mimic u i j
  let ps := [boundBox m i y,boundBox m j y,boundBox m k (pay u A k k-1)]
  have eq : cap r B l = (fun s => ∑ x, r s x) := by
    funext t
    simp [cap,full]
  have nz : ∀ p ∈ ps, 0 ≤ p.den := by
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (h|h|h) <;> subst p <;> exact zero_le_one
  have z := run r ps B pos nz l n (eq.symm ▸ start)
  have cv (X : Owner m) (i j : I) : value (castRow u) X i j = (pay u X i j : ℝ) := by
    simp only [value,castRow,pay,Int.cast_sum]
  rw [cv,cv,Int.cast_le] at bill
  have ri : pay r B i i = pay u B i i := by simp [r,pay,mimic,ij]
  have rj : pay r B j j = pay u B i j := by simp [r,pay,mimic]
  have rk : pay r B k k = pay u B k k := by simp [r,pay,mimic,kj]
  simp only [hit,ps,List.any_cons,List.any_nil,Bool.or_eq_true,decide_eq_true_eq,
    boundBox,one_mul,ri,rj,rk,Bool.false_eq_true,or_false] at z
  have d : min (pay u B i i) (pay u B i j) ≤ y := by omega
  rw [cv,cv,cv]
  exact_mod_cast (mul_le_mul_of_nonneg_left d na).trans lim

def u9 : Row 9 := ![![34, 15, 37, 4, 7, 7, 5, 2, 1],![20, 37, 40, 7, 1, 1, 2, 3, 1],![68, 67, 53, 18, 10, 10, 5, 3, 1]]
def ps9 : List (Box 9) :=
  [⟨1,2,0,53,86,87,44,![0, 2, 1, 2, 0, 0, 0, 1, 1]⟩,
   ⟨0,1,2,98,86,87,42,![1, 2, 0, 2, 2, 1, 0, 2, 1]⟩,
   ⟨2,0,1,52,86,87,78,![2, 0, 1, 1, 2, 0, 1, 1, 0]⟩,
   ⟨1,2,0,90,86,87,11,![0, 2, 0, 1, 0, 0, 0, 1, 1]⟩,
   ⟨0,1,2,163,86,87,15,![2, 2, 1, 2, 2, 0, 0, 0, 0]⟩,
   ⟨2,0,1,81,86,87,43,![2, 1, 1, 0, 0, 0, 0, 1, 1]⟩,
   ⟨2,0,1,100,86,87,21,![1, 1, 1, 2, 0, 0, 2, 1, 0]⟩,
   ⟨2,0,1,40,86,87,91,![2, 0, 1, 2, 0, 0, 2, 0, 0]⟩,
   ⟨1,2,0,19,86,87,51,![2, 2, 1, 1, 0, 0, 0, 1, 1]⟩,
   ⟨0,1,2,138,86,87,24,![2, 2, 1, 0, 0, 0, 0, 2, 0]⟩,
   ⟨0,1,2,88,86,87,45,![1, 2, 0, 2, 1, 0, 1, 2, 0]⟩,
   ⟨2,0,1,48,86,87,81,![2, 0, 1, 1, 2, 0, 0, 2, 1]⟩,
   ⟨1,2,0,48,86,87,45,![0, 2, 1, 2, 0, 0, 1, 1, 2]⟩,
   ⟨2,0,1,45,86,87,87,![2, 0, 1, 2, 0, 0, 1, 1, 2]⟩,
   ⟨0,1,2,111,86,87,36,![1, 2, 0, 2, 2, 2, 2, 1, 2]⟩,
   ⟨1,2,0,59,86,87,38,![0, 2, 1, 0, 0, 0, 0, 0, 2]⟩,
   ⟨0,1,2,95,86,87,43,![1, 2, 0, 2, 2, 1, 0, 1, 0]⟩,
   ⟨0,1,2,86,86,87,46,![1, 2, 0, 2, 1, 0, 1, 0, 2]⟩,
   ⟨1,2,0,86,86,87,12,![0, 2, 0, 1, 0, 0, 1, 1, 0]⟩,
   ⟨2,0,1,54,86,87,68,![2, 0, 1, 1, 1, 1, 1, 1, 0]⟩,
   ⟨2,0,1,50,86,87,79,![2, 0, 1, 1, 2, 0, 0, 1, 2]⟩,
   ⟨2,0,1,47,86,87,82,![2, 0, 1, 1, 2, 0, 0, 2, 2]⟩,
   ⟨2,0,1,46,86,87,86,![2, 0, 1, 2, 0, 0, 1, 1, 1]⟩]
def best9 : Owner 9 := ![0, 2, 1, 2, 0, 0, 1, 1, 2]

set_option maxHeartbeats 8000000 in
lemma no9 : blocked 86 87 (castRow u9) := by
  apply check 86 87 (by decide) (by decide) u9 ps9 [0, 1, 2, 3, 4, 5, 6, 7, 8]
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
lemma yes9 : acceptable (castRow u9) 86 87 best9 := by
  rintro i j k B (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) bill
  · refine judge u9 0 1 2 (by decide) (by decide) best9 86 87 46
      (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8] B ?_ ?_ ?_ ?_ ?_ bill
    all_goals decide +kernel
  · refine judge u9 1 2 0 (by decide) (by decide) best9 86 87 45
      (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8] B ?_ ?_ ?_ ?_ ?_ bill
    all_goals decide +kernel
  · refine judge u9 2 0 1 (by decide) (by decide) best9 86 87 87
      (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8] B ?_ ?_ ?_ ?_ ?_ bill
    all_goals decide +kernel

def u10 : Row 10 := ![![144, 105, 137, 33, 29, 20, 24, 7, 9, 1],![162, 149, 127, 33, 8, 9, 0, 9, 6, 2],![126, 133, 136, 40, 24, 13, 19, 6, 3, 2]]
def ps10 : List (Box 10) :=
  [⟨2,0,1,210,175,176,162,![1, 2, 0, 1, 0, 2, 2, 1, 1, 0]⟩,
   ⟨1,2,0,210,175,176,179,![2, 1, 0, 1, 0, 0, 0, 2, 2, 2]⟩,
   ⟨0,1,2,203,175,176,167,![1, 2, 0, 2, 2, 0, 1, 2, 0, 0]⟩,
   ⟨1,2,0,354,175,176,50,![0, 2, 0, 1, 0, 0, 0, 1, 1, 1]⟩,
   ⟨2,0,1,440,175,176,52,![1, 1, 1, 2, 0, 2, 0, 0, 0, 1]⟩,
   ⟨0,1,2,395,175,176,61,![2, 2, 2, 1, 1, 0, 0, 0, 0, 0]⟩,
   ⟨2,0,1,331,175,176,86,![1, 1, 2, 0, 0, 1, 0, 1, 0, 1]⟩,
   ⟨2,0,1,171,175,176,184,![1, 2, 0, 2, 0, 2, 0, 1, 0, 0]⟩,
   ⟨1,2,0,190,175,176,184,![2, 1, 0, 1, 0, 2, 0, 2, 2, 1]⟩,
   ⟨2,0,1,188,175,176,176,![1, 2, 0, 0, 2, 1, 2, 1, 1, 1]⟩,
   ⟨2,0,1,221,175,176,155,![1, 2, 0, 1, 2, 1, 0, 1, 1, 1]⟩,
   ⟨1,2,0,253,175,176,158,![2, 1, 0, 0, 0, 0, 0, 1, 0, 0]⟩,
   ⟨0,1,2,188,175,176,175,![1, 2, 0, 2, 0, 2, 1, 1, 0, 2]⟩,
   ⟨0,1,2,237,175,176,144,![1, 2, 0, 2, 2, 2, 2, 2, 0, 2]⟩,
   ⟨2,0,1,201,175,176,166,![1, 2, 0, 1, 0, 2, 2, 0, 1, 2]⟩,
   ⟨0,1,2,296,175,176,91,![1, 2, 2, 0, 0, 0, 2, 2, 0, 2]⟩,
   ⟨0,1,2,199,175,176,170,![1, 2, 0, 2, 2, 1, 0, 1, 0, 2]⟩,
   ⟨0,1,2,179,175,176,182,![1, 2, 0, 2, 1, 0, 0, 2, 1, 0]⟩,
   ⟨0,1,2,173,175,176,185,![1, 2, 0, 2, 0, 0, 1, 1, 1, 1]⟩,
   ⟨1,2,0,344,175,176,51,![0, 2, 0, 1, 0, 1, 0, 1, 0, 0]⟩,
   ⟨1,2,0,199,175,176,182,![2, 1, 0, 1, 0, 2, 0, 2, 0, 2]⟩,
   ⟨2,0,1,195,175,176,168,![1, 2, 0, 1, 2, 0, 0, 2, 2, 2]⟩]
def best10 : Owner 10 := ![1, 2, 0, 2, 0, 1, 0, 1, 1, 2]

set_option maxHeartbeats 8000000 in
lemma no10 : blocked 175 176 (castRow u10) := by
  apply check 175 176 (by decide) (by decide) u10 ps10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  all_goals decide +kernel

set_option maxHeartbeats 8000000 in
lemma yes10 : acceptable (castRow u10) 175 176 best10 := by
  rintro i j k B (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) bill
  · refine judge u10 0 1 2 (by decide) (by decide) best10 175 176 184
      (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] B ?_ ?_ ?_ ?_ ?_ bill
    all_goals decide +kernel
  · refine judge u10 1 2 0 (by decide) (by decide) best10 175 176 184
      (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] B ?_ ?_ ?_ ?_ ?_ bill
    all_goals decide +kernel
  · refine judge u10 2 0 1 (by decide) (by decide) best10 175 176 176
      (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] B ?_ ?_ ?_ ?_ ?_ bill
    all_goals decide +kernel

end MannaChoices
open MannaChoices

theorem mixed_manna_directed_divider_obstruction :
    (∃ v : Fin 3 → Fin 9 → ℝ, (∀ i x, 0 < v i x) ∧ blocked 86 87 v ∧
      ∃ A, acceptable v 86 87 A) ∧
    (∃ v : Fin 3 → Fin 10 → ℝ, (∀ i x, 0 ≤ v i x) ∧ (∃ i x, v i x = 0) ∧
      blocked 175 176 v ∧ ∃ A, acceptable v 175 176 A) := by
  refine ⟨⟨castRow u9,?_,no9,best9,yes9⟩,⟨castRow u10,?_,?_,no10,best10,yes10⟩⟩
  · intro i x
    rw [castRow]
    exact_mod_cast (show ∀ i x, 0 < u9 i x by decide +kernel) i x
  · intro i x
    rw [castRow]
    exact_mod_cast (show ∀ i x, 0 ≤ u10 i x by decide +kernel) i x
  · exact ⟨1,6,by simp [castRow,u10]⟩
