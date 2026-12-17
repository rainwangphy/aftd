import AFTD.Prelude
import AFTD.Kb.Tcs.Bit

/-!
# no_clash_teaching_two_attains_quadratic_bound

Topic: learning   Node: 86bcd4405acb

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Related extremal question in arXiv:2205.02792, Open Problem 2. Balance four ordered groups of coordinates. Put one word at each internal pair and two or three words at each pair of markers in different groups. Twenty templates specify labels by the positions relative to the markers. The kernel checks all thirteen interval orders. This uses a single map on the full domain.

A no-clash teaching map assigns each binary word in a class at most two coordinates, so that each two words differ on the union of their assignments. For every n there exists a class with such a map of size ⌊(9n²−4n)/8⌋ on n coordinates.
-/

open Finset
namespace TeachBlocks
def lo : Fin 20 → Fin 4 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3]
def hi : Fin 20 → Fin 4 := ![0, 1, 1, 2, 2, 2, 3, 3, 3, 1, 2, 2, 2, 3, 3, 3, 2, 3, 3, 3]
def pattern : Fin 20 → ℕ := ![6, 961, 31870, 1044510, 3102, 1047521, 130078, 99297, 917532, 32448, 1045471, 1044512, 3968, 130175, 130944, 918431, 1022944, 62463, 921568, 427007]

def bit (t : Fin 20) (i : Fin 4) (a b : ℕ) : Bool :=
  (pattern t).testBit (5*i.val + (if i=lo t then a else 0) + (if i=hi t then b else 0))

abbrev Clear (t u : Fin 20) (a b c d : ℕ) : Prop :=
  (t=u ∧ a=1 ∧ d=1) ∨
  bit t (lo t) 1 0 ≠ bit u (lo t) a b ∨ bit t (hi t) 2 1 ≠ bit u (hi t) c d ∨
  bit t (lo u) (2-a) (2-c) ≠ bit u (lo u) 1 0 ∨
  bit t (hi u) (2-b) (2-d) ≠ bit u (hi u) 2 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table0 : ∀ t u : Fin 20, Clear t u 0 0 0 0 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table1 : ∀ t u : Fin 20, Clear t u 0 0 1 0 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table2 : ∀ t u : Fin 20, Clear t u 0 0 2 0 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table3 : ∀ t u : Fin 20, Clear t u 0 0 2 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table4 : ∀ t u : Fin 20, Clear t u 0 0 2 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table5 : ∀ t u : Fin 20, Clear t u 1 0 2 0 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table6 : ∀ t u : Fin 20, Clear t u 1 0 2 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table7 : ∀ t u : Fin 20, Clear t u 1 0 2 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table8 : ∀ t u : Fin 20, Clear t u 2 0 2 0 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table9 : ∀ t u : Fin 20, Clear t u 2 0 2 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table10 : ∀ t u : Fin 20, Clear t u 2 0 2 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table11 : ∀ t u : Fin 20, Clear t u 2 1 2 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table12 : ∀ t u : Fin 20, Clear t u 2 2 2 2 := by decide +kernel

def pos (x y : ℕ) := if x<y then 0 else if x=y then 1 else 2
lemma turn (x y : ℕ) : pos y x=2-pos x y := by unfold pos;split_ifs <;> omega
lemma tie (x y : ℕ) : pos x y=1 ↔ x=y := by
  by_cases e : x=y
  · subst y;simp [pos]
  by_cases l : x<y <;> simp [pos,l,e]

set_option maxHeartbeats 1000000 in
lemma compare_all (t u : Fin 20) (x y z w : ℕ) (xy : x<y) (zw : z<w) :
    Clear t u (pos x z) (pos x w) (pos y z) (pos y w) := by
  rcases lt_trichotomy x z with h|h|h
  · rcases lt_trichotomy y z with r|r|r
    · rw [show pos x z=0 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=0 by unfold pos; split_ifs <;> omega,
        show pos y w=0 by unfold pos; split_ifs <;> omega] <;> exact table0 t u
    · rw [show pos x z=0 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=1 by unfold pos; split_ifs <;> omega,
        show pos y w=0 by unfold pos; split_ifs <;> omega] <;> exact table1 t u
    rcases lt_trichotomy y w with m|m|m
    · rw [show pos x z=0 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=0 by unfold pos; split_ifs <;> omega] <;> exact table2 t u
    · rw [show pos x z=0 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=1 by unfold pos; split_ifs <;> omega] <;> exact table3 t u
    · rw [show pos x z=0 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=2 by unfold pos; split_ifs <;> omega] <;> exact table4 t u
  · rcases lt_trichotomy y w with m|m|m
    · rw [show pos x z=1 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=0 by unfold pos; split_ifs <;> omega] <;> exact table5 t u
    · rw [show pos x z=1 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=1 by unfold pos; split_ifs <;> omega] <;> exact table6 t u
    · rw [show pos x z=1 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=2 by unfold pos; split_ifs <;> omega] <;> exact table7 t u
  rcases lt_trichotomy x w with r|r|r
  · rcases lt_trichotomy y w with m|m|m
    · rw [show pos x z=2 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=0 by unfold pos; split_ifs <;> omega] <;> exact table8 t u
    · rw [show pos x z=2 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=1 by unfold pos; split_ifs <;> omega] <;> exact table9 t u
    · rw [show pos x z=2 by unfold pos; split_ifs <;> omega,
        show pos x w=0 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=2 by unfold pos; split_ifs <;> omega] <;> exact table10 t u
  · rw [show pos x z=2 by unfold pos; split_ifs <;> omega,
        show pos x w=1 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=2 by unfold pos; split_ifs <;> omega] <;> exact table11 t u
  · rw [show pos x z=2 by unfold pos; split_ifs <;> omega,
        show pos x w=2 by unfold pos; split_ifs <;> omega,
        show pos y z=2 by unfold pos; split_ifs <;> omega,
        show pos y w=2 by unfold pos; split_ifs <;> omega] <;> exact table12 t u

abbrev Coord (s : Fin 4 → ℕ) := Σ i, Fin (s i)
abbrev Options (s : Fin 4 → ℕ) (i j : Fin 4) :=
  {p : Fin (s i) × Fin (s j) // i≠j ∨ p.1.val<p.2.val}
abbrev Row (s : Fin 4 → ℕ) := Σ t : Fin 20, Options s (lo t) (hi t)
variable {s : Fin 4 → ℕ}
def left (i : Row s) : Coord s := ⟨lo i.1,i.2.val.1⟩
def right (i : Row s) : Coord s := ⟨hi i.1,i.2.val.2⟩
def rank (x : Coord s) := (∑ i,s i) * x.1.val + x.2.val

lemma rank_lt (x y : Coord s) (h : x.1 < y.1) : rank x < rank y := by
  have b : s x.1 ≤ ∑ i,s i := single_le_sum (fun i _ => Nat.zero_le (s i)) (mem_univ _)
  have z := Nat.mul_le_mul_left (∑ i,s i) (show x.1.val+1≤y.1.val from h)
  rw [Nat.mul_add,Nat.mul_one] at z
  unfold rank
  omega

lemma inc (i : Row s) : rank (left i) < rank (right i) := by
  have le : lo i.1 ≤ hi i.1 := (show ∀ t,lo t ≤ hi t by decide +kernel) _
  rcases lt_or_eq_of_le le with e|e
  · exact rank_lt _ _ e
  have h := i.2.property.resolve_left (not_not.mpr e)
  simp only [rank,left,right,e]
  exact Nat.add_lt_add_left h _

lemma ext (i j : Row s) (a : i.1=j.1) (b : rank (left i)=rank (left j))
    (c : rank (right i)=rank (right j)) : i=j := by
  rcases i with ⟨t,i⟩
  rcases j with ⟨u,j⟩
  change t=u at a
  subst u
  simp only [rank,left,right,Nat.add_right_inj] at b c
  exact congrArg (Sigma.mk t) (Subtype.ext (Prod.ext (Fin.ext b) (Fin.ext c)))

def word (i : Row s) (x : Coord s) : Bool :=
  bit i.1 x.1 (pos (rank x) (rank (left i))) (pos (rank x) (rank (right i)))
def pair (i : Row s) : Finset (Coord s) := {left i,right i}

lemma sep (i j : Row s) (n : i≠j) :
    ∃ x, (x∈pair i ∨ x∈pair j) ∧ word i x ≠ word j x := by
  let a := rank (left i)
  let b := rank (right i)
  let c := rank (left j)
  let d := rank (right j)
  have fst (i : Row s) : word i (left i)=bit i.1 (lo i.1) 1 0 := by
    have h := inc i
    simp only [word,pos,lt_self_iff_false,ite_false,ite_true,h]
    rfl
  have snd (i : Row s) : word i (right i)=bit i.1 (hi i.1) 2 1 := by
    have h := inc i
    simp only [word,pos,lt_self_iff_false,ite_false,ite_true,not_lt.mpr h.le,Ne.symm h.ne]
    rfl
  rcases compare_all i.1 j.1 a b c d (inc i) (inc j) with e|e|e|e|e
  · exact (n (ext i j e.1 ((tie a c).mp e.2.1) ((tie b d).mp e.2.2))).elim
  · refine ⟨left i,Or.inl (by simp [pair]),?_⟩
    rw [fst];exact e
  · refine ⟨right i,Or.inl (by simp [pair]),?_⟩
    rw [snd];exact e
  · refine ⟨left j,Or.inr (by simp [pair]),?_⟩
    rw [fst]
    unfold word
    rw [turn a c,turn b c]
    exact e
  refine ⟨right j,Or.inr (by simp [pair]),?_⟩
  rw [snd]
  unfold word
  rw [turn a d,turn b d]
  exact e

lemma size_opt (s : Fin 4 → ℕ) (i j : Fin 4) :
    Fintype.card (Options s i j) = if i=j then (s i).choose 2 else s i*s j := by
  rw [Fintype.card_subtype]
  by_cases e : i=j
  · subst j
    simp only [ne_eq,not_true_eq_false,false_or,ite_true]
    have h := Fintype.card_product_filter_lt (α:=Fin (s i))
    rw [Fintype.card_fin] at h
    refine Eq.trans ?_ h
    congr 1
  simp [e]

set_option maxHeartbeats 2500000 in
lemma size_row (s : Fin 4 → ℕ) :
    Fintype.card (Row s) =
      (s 0).choose 2 + (s 1).choose 2 + (s 2).choose 2 + (s 3).choose 2 +
      2*s 0*s 1 + 2*s 2*s 3 + 3*(s 0+s 1)*(s 2+s 3) := by
  rw [Fintype.card_sigma]
  simp_rw [size_opt]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (s 0).choose 2 + (s 0 * s 1 + (s 0 * s 1 + (s 0 * s 2 + (s 0 * s 2 + (s 0 * s 2 + (s 0 * s 3 + (s 0 * s 3 + (s 0 * s 3 + ((s 1).choose 2 + (s 1 * s 2 + (s 1 * s 2 + (s 1 * s 2 + (s 1 * s 3 + (s 1 * s 3 + (s 1 * s 3 + ((s 2).choose 2 + (s 2 * s 3 + (s 2 * s 3 + ((s 3).choose 2 + (0)))))))))))))))))))) = _
  ring

lemma binom (n : ℕ) : 2*n.choose 2+n = n^2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [show Nat.factorial 2 = 2 by decide,Nat.descFactorial_succ,Nat.descFactorial_one] at h
  rw [←h]
  cases n <;> simp <;> ring

lemma choose_size (n : ℕ) : ∃ s : Fin 4 → ℕ,
    Fintype.card (Coord s)=n ∧ Fintype.card (Row s) = (9*n^2-4*n)/8 := by
  let q := n/4
  have r : n=4*q ∨ n=4*q+1 ∨ n=4*q+2 ∨ n=4*q+3 := by unfold q;omega
  have b := binom q
  have c := binom (q+1)
  rcases r with r|r|r|r <;>
    [refine ⟨![q,q,q,q],?_,?_⟩;refine ⟨![q+1,q,q,q],?_,?_⟩;
     refine ⟨![q+1,q,q+1,q],?_,?_⟩;refine ⟨![q+1,q+1,q+1,q],?_,?_⟩]
  all_goals
    rw [r]
    first
    | rw [size_row]
    | rw [Fintype.card_sigma]
    simp [Fin.sum_univ_succ] <;> ring_nf at b c ⊢ <;> omega
end TeachBlocks
open TeachBlocks

theorem no_clash_teaching_two_attains_quadratic_bound (n : ℕ) :
    ∃ (H : Set (Fin n → Bool)) (T : (Fin n → Bool) → Finset (Fin n)),
      H.ncard = (9*n^2-4*n)/8 ∧ (∀ h∈H, (T h).card ≤ 2) ∧
      ∀ g∈H, ∀ h∈H, g≠h → ∃ x, (x∈T g ∨ x∈T h) ∧ g x≠h x := by
    classical
    obtain ⟨s,size,card⟩ := choose_size n
    let e := Fintype.equivFinOfCardEq size
    let f := fun i : Row s => word i ∘ e.symm
    have d (i j : Row s) (ne : i≠j) :
        ∃ x, (x∈(pair i).image e ∨ x∈(pair j).image e) ∧ f i x≠f j x := by
      obtain ⟨x,m,a⟩ := sep i j ne
      exact ⟨e x,m.imp (mem_image_of_mem _) (mem_image_of_mem _),by simpa [f] using a⟩
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      obtain ⟨x,_,h⟩ := d i j ne
      exact h (congrFun eq x)
    let T := fun h => if m : h∈Set.range f then (pair (Classical.choose m)).image e else ∅
    have v (i) : T (f i) = (pair i).image e := by
      have m : f i∈Set.range f := ⟨_,rfl⟩
      simp only [T,dif_pos m,inj (Classical.choose_spec m)]
    refine ⟨Set.range f,T,?_,?_,?_⟩
    · rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
    · rintro _ ⟨i,rfl⟩
      rw [v]
      exact card_image_le.trans ((card_insert_le _ _).trans (by simp))
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    rw [v,v]
    exact d i j (fun h => ne (congrArg f h))
