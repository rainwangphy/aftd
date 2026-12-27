import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseForwardWeights

/-!
# prefix_two_sparse_star_neighbor_cuts

Topic: combinatorics   Node: bdd1733b0d9d

Provenance: original. Related work: OP-4561, Section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf. New weighted star estimate for OP-4561 via increasing histories. See the one-sided interval problem in https://arxiv.org/pdf/2202.02217 section 4. Related AFTD nodes prefix_two_sparse_star_equal_reduction and prefix_two_sparse_from_three_weight_leaves concern other reductions.

There exists a natural H such that for all natural d,n, any word with leaf labels e(t) in Fin d, weights w(t) in [1/2,1] for 0 ≤ t < n and arbitrary finite sets R(i) of labels satisfying e(u) ∈ R(e(t)) whenever 0 ≤ t < u < n and u ≤ t+H, admits signs s(t) in {−1,1} for t<n with the following property. For every k ≤ n and every subset S of Fin d, the signed sum of weights on the first k visits restricted to labels in S has absolute value at most 264H + 66g(S), where g counts ordered pairs (i,j) with j ∈ R(i) and exactly one of i,j in S. The word and the signs are functions on the naturals, with no conditions after the first n positions.
-/

open Finset

private lemma bfWalk {d : ℕ} (n : ℕ) (e : ℕ → Fin d) (w : ℕ → ℝ)
    (hw : ∀ t < n, 0 ≤ w t) (F : ℕ → Finset (Fin d) → ℝ)
    (h0 : ∀ S, 0 ≤ F 0 S)
    (hstep : ∀ t < n, ∀ S, F t S ≤ F (t+1) S + if e t ∈ S then w t else 0)
    (hpair : ∀ t < n, ∀ A B, e t ∈ A → e t ∈ B →
      F t (A \ B) + F t (B \ A) + 2*w t ≤ F (t+1) A + F (t+1) B) :
    ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
      ∀ k ≤ n, ∀ S : Finset (Fin d),
        |∑ t ∈ range k, if e t ∈ S then s t*w t else 0| ≤ F k S := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, ?_⟩
    intro k hk S
    have heq : k = 0 := by omega
    subst k
    simpa using h0 S
  | succ n ih =>
    obtain ⟨s, hs, hsum⟩ := ih
      (fun t ht => hw t (by omega))
      (fun t ht => hstep t (by omega))
      (fun t ht => hpair t (by omega))
    let X (S : Finset (Fin d)) :=
      ∑ t ∈ range n, if e t ∈ S then s t*w t else 0
    have old (S : Finset (Fin d)) : |X S| ≤ F n S := hsum n le_rfl S
    have nextSign : ∃ z : ℝ, (z = 1 ∨ z = -1) ∧ ∀ S : Finset (Fin d),
        |X S + (if e n ∈ S then z*w n else 0)| ≤ F (n+1) S := by
      by_cases pos : ∀ S : Finset (Fin d),
          |X S + (if e n ∈ S then (1 : ℝ)*w n else 0)| ≤ F (n+1) S
      · exact ⟨1, Or.inl rfl, pos⟩
      push Not at pos
      obtain ⟨A, bad⟩ := pos
      have stepA := hstep n (Nat.lt_succ_self n) A
      have ea : e n ∈ A := by
        by_contra hn
        simp only [if_neg hn, add_zero] at stepA bad
        exact (not_lt_of_ge ((old A).trans stepA)) bad
      simp only [if_pos ea, one_mul] at stepA bad
      have hOver : F (n+1) A < X A + w n := by
        by_contra! h
        apply (not_le_of_gt bad)
        exact abs_le.mpr ⟨by linarith only [stepA, (abs_le.mp (old A)).1], h⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      intro B
      have stepB := hstep n (Nat.lt_succ_self n) B
      by_cases eb : e n ∈ B
      · simp only [if_pos eb, neg_one_mul] at stepB ⊢
        refine abs_le.mpr ⟨?_, by linarith only [stepB, (abs_le.mp (old B)).2]⟩
        have diff : X A - X B = X (A \ B) - X (B \ A) := by
          unfold X
          rw [← sum_sub_distrib, ← sum_sub_distrib]
          refine sum_congr rfl ?_
          intro t _
          by_cases ha : e t ∈ A <;> by_cases hb : e t ∈ B <;>
            simp [ha, hb]
        have pair := hpair n (Nat.lt_succ_self n) A B ea eb
        linarith only [hOver, diff, pair, (abs_le.mp (old (A \ B))).2,
          (abs_le.mp (old (B \ A))).1]
      · simp only [if_neg eb, add_zero] at stepB ⊢
        exact (old B).trans stepB
    obtain ⟨z, hz, hnew⟩ := nextSign
    let s' : ℕ → ℝ := fun t => if t = n then z else s t
    have prior (k : ℕ) (hk : k ≤ n) (S : Finset (Fin d)) :
        (∑ t ∈ range k, if e t ∈ S then s' t*w t else 0) =
          ∑ t ∈ range k, if e t ∈ S then s t*w t else 0 := by
      refine sum_congr rfl ?_
      intro t ht
      have hn : t ≠ n := ne_of_lt (lt_of_lt_of_le (mem_range.mp ht) hk)
      simp [s', hn]
    refine ⟨s', ?_, ?_⟩
    · intro t ht
      by_cases hn : t = n
      · subst t
        simpa [s'] using hz
      · simpa [s', hn] using hs t (by omega)
    · intro k hk S
      by_cases hn : k = n+1
      · subst k
        have heq : s' n = z := by simp [s']
        rw [sum_range_succ, prior n le_rfl S, heq]
        exact hnew S
      · have hkn : k ≤ n := by omega
        rw [prior k hkn S]
        exact hsum k hkn S

open Finset

private noncomputable def bfEdge {d : ℕ} (S : Finset (Fin d)) (x y : Fin d) : ℝ :=
  if x ∈ S ↔ y ∈ S then 0 else 1

private noncomputable def bfCut {d : ℕ} (R : Fin d → Finset (Fin d))
    (S : Finset (Fin d)) : ℝ :=
  ∑ x, ∑ y ∈ R x, bfEdge S x y

private lemma bfCut_nn {d : ℕ} (R : Fin d → Finset (Fin d))
    (S : Finset (Fin d)) : 0 ≤ bfCut R S := by
  unfold bfCut
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  unfold bfEdge
  split <;> norm_num

private lemma bfCut_pay {d : ℕ} (R : Fin d → Finset (Fin d))
    (A B : Finset (Fin d)) (i : Fin d) (hi : i ∈ A) (hj : i ∈ B) :
    bfCut R (A \ B) + bfCut R (B \ A) + (if R i ⊆ A ∪ B then 0 else 2) ≤
      bfCut R A + bfCut R B := by
  let gap (x y : Fin d) := bfEdge A x y + bfEdge B x y -
    (bfEdge (A \ B) x y + bfEdge (B \ A) x y)
  have pos (x y) : 0 ≤ gap x y := by
    by_cases ax : x ∈ A <;> by_cases bx : x ∈ B <;>
      by_cases ay : y ∈ A <;> by_cases by' : y ∈ B <;>
        norm_num [gap, bfEdge, ax, bx, ay, by']
  have row (x) : 0 ≤ ∑ y ∈ R x, gap x y :=
    sum_nonneg fun y _ => pos x y
  have bound : (if R i ⊆ A ∪ B then (0 : ℝ) else 2) ≤
      ∑ x, ∑ y ∈ R x, gap x y := by
    split
    · exact sum_nonneg fun x _ => row x
    · rename_i no
      have bad : ∃ y ∈ R i, y ∉ A ∪ B := by
        by_contra none
        apply no
        intro y hy
        exact Classical.byContradiction fun outside => none ⟨y, hy, outside⟩
      obtain ⟨y, hy, out⟩ := bad
      have ay : y ∉ A := fun h => out (mem_union_left _ h)
      have by' : y ∉ B := fun h => out (mem_union_right _ h)
      calc
        (2 : ℝ) = gap i y := by norm_num [gap, bfEdge, hi, hj, ay, by']
        _ ≤ ∑ z ∈ R i, gap i z := single_le_sum (fun z _ => pos i z) hy
        _ ≤ ∑ x, ∑ z ∈ R x, gap x z := single_le_sum (fun x _ => row x) (mem_univ i)
  have expand : (∑ x, ∑ y ∈ R x, gap x y) =
      bfCut R A + bfCut R B - (bfCut R (A \ B) + bfCut R (B \ A)) := by
    simp only [gap, bfCut, sum_sub_distrib, sum_add_distrib]
  rw [expand] at bound
  exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp bound)

open Finset
set_option maxHeartbeats 1000000
private noncomputable def bfpQ {d : ℕ} (n : ℕ) (e : ℕ → Fin d)
    (W : ℕ → ℕ → ℝ) (t : ℕ) (A : Finset (Fin d)) :=
  ∑ u ∈ range n, if e u ∈ A then W t u else 0

private noncomputable def bfpP {d : ℕ} (n : ℕ) (e : ℕ → Fin d)
    (W : ℕ → ℕ → ℝ) (t : ℕ) (S : Finset (Fin d)) :=
  ∑ u ∈ range n, if e u ∈ S then W u t else 0

private noncomputable def bfpStep {d : ℕ} (n : ℕ) (e : ℕ → Fin d)
    (W : ℕ → ℕ → ℝ) (t : ℕ) (S A : Finset (Fin d)) :=
  if e t ∈ S then -(1:ℝ)/2 else if e t ∈ A then
    -1 + 66*(1 - ∑ u ∈ range n, W t u) + 132*bfpQ n e W t A - 128*bfpP n e W t S
  else 0

private lemma bfpPair {d : ℕ} (n : ℕ) (e : ℕ → Fin d) (W : ℕ → ℕ → ℝ)
    (hp : ∀ t u, 0 ≤ W t u) (hr : ∀ t, ∑ u ∈ range n, W t u ≤ 1)
    (hc : ∀ u, ∑ t ∈ range n, W t u ≤ 1)
    (R : Fin d → Finset (Fin d)) (t : ℕ)
    (hne : ∀ u < n, W t u ≠ 0 → e u ∈ R (e t))
    (A B : Finset (Fin d)) (ha : e t ∈ A) (hb : e t ∈ B) :
    2 + 66*(bfCut R (A \ B) + bfCut R (B \ A)) ≤
    bfpStep n e W t (A \ B) A + bfpStep n e W t (B \ A) B + 66*(bfCut R A + bfCut R B) := by
  have hcut := bfCut_pay R A B (e t) ha hb
  have hh : bfpP n e W t (A \ B) + bfpP n e W t (B \ A) ≤ 1 := by
    unfold bfpP
    rw [← sum_add_distrib]
    refine le_trans (sum_le_sum fun u _ => ?_) (hc t)
    by_cases h : e u ∈ A <;> by_cases g : e u ∈ B <;> simp [h,g,hp]
  simp only [bfpStep,mem_sdiff,ha,hb,not_true_eq_false, and_false,if_false,if_true]
  by_cases hy : R (e t) ⊆ A ∪ B
  · rw [if_pos hy] at hcut
    have hq : ∑ u ∈ range n, W t u ≤ bfpQ n e W t A + bfpQ n e W t B := by
      unfold bfpQ
      rw [← sum_add_distrib]
      refine sum_le_sum fun u hu => ?_
      by_cases h : W t u = 0
      · simp [h]
      have h1 := mem_union.mp (hy (hne u (mem_range.mp hu) h))
      split_ifs <;> first | tauto | linarith [hp t u]
    linarith only [hh,hcut,hq]
  · rw [if_neg hy] at hcut
    have hq (C) : 0 ≤ bfpQ n e W t C := by
      refine sum_nonneg fun u _ => ?_
      split <;> simp [hp]
    linarith only [hh,hcut,hq A,hq B,hr t]

private noncomputable def bfpCost (n : ℕ) (W : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (t : ℕ) :=
  x t * (132 * (∑ u ∈ range n, W t u * y u) -
    128 * (∑ u ∈ range n, W u t * (x u + y u)))

private lemma bfpReorder (n : ℕ) (W : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    ∑ t ∈ range n, bfpCost n W x y t =
    ∑ t ∈ range n, ∑ u ∈ range n, W t u *
      (132*x t*y u - 128*(x t+y t)*x u) := by
  unfold bfpCost
  simp_rw [mul_sub, mul_sum, sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    ring
  · rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    ring

private lemma bfpPath {d : ℕ} (n H : ℕ) (e : ℕ → Fin d) (W : ℕ → ℕ → ℝ)
    (hp : ∀ t u, 0 ≤ W t u) (hf : ∀ t u, W t u ≠ 0 → t < u ∧ u ≤ t+H)
    (hr : ∀ t, ∑ u ∈ range n, W t u ≤ 1)
    (hi : ∀ t, H ≤ t → t+H ≤ n → (∑ u ∈ range n, W t u) = 1)
    (hb : ∀ x y : ℕ → ℝ,
      ∑ t ∈ range n, ∑ u ∈ range n, W t u *
        (132*x t*y u - 128*(x t+y t)*x u) ≤
      (∑ t ∈ range n, ((x t)^2 + (y t)^2))/4)
    (m : ℕ) (hm : m ≤ n) (S : ℕ → Finset (Fin d)) (hs : Monotone S) :
    ∑ t ∈ range m, bfpStep n e W t (S t) (S (t+1)) ≤ 264*(H:ℝ) := by
  let x (t : ℕ) : ℝ := if t < m ∧ e t ∉ S t ∧ e t ∈ S (t+1) then 1 else 0
  let y (t : ℕ) : ℝ := if t < m ∧ e t ∈ S t then 1 else 0
  let bad := range H ∪ Ico (m-H) m
  let loss (t : ℕ) : ℝ := if t ∈ bad then 132 else 0
  have hn (t) : 0 ≤ loss t := by unfold loss; split <;> norm_num
  have bh : ∑ t ∈ range n, loss t ≤ 264*(H:ℝ) := by
    have hd : bad.card ≤ 2*H := by
      refine (card_union_le _ _).trans ?_
      rw [card_range,Nat.card_Ico]; omega
    have hd' : (↑((range n).filter (· ∈ bad)).card : ℝ) ≤ 2*(H:ℝ) := by
      exact_mod_cast (card_le_card (show (range n).filter (· ∈ bad) ⊆ bad from
        fun _ ht => (mem_filter.mp ht).2)).trans hd
    unfold loss
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    linarith
  have hback (t) (ht : t < m) : (∑ u ∈ range n, W u t * (x u + y u)) ≤
      bfpP n e W t (S t) := by
    refine sum_le_sum fun u _ => ?_
    by_cases hu : W u t = 0
    · simp [hu]
    have hlt := (hf u t hu).1
    have h1 : e u ∈ S u → e u ∈ S t := fun h => hs hlt.le h
    have h2 : e u ∈ S (u+1) → e u ∈ S t := fun h => hs hlt h
    have h3 : u < m := lt_trans hlt ht
    unfold x y
    split_ifs <;> first | tauto | linarith [hp u t]
  have hfront (t) (ht : t < m) :
      66*(1 - ∑ u ∈ range n, W t u) + 132*bfpQ n e W t (S (t+1)) ≤
      132*(∑ u ∈ range n, W t u * y u) + loss t := by
    by_cases ht' : t ∈ bad
    · have h1 : bfpQ n e W t (S (t+1)) ≤ ∑ u ∈ range n, W t u := by
        refine sum_le_sum fun u _ => ?_
        split <;> simp [hp]
      have h2 : 0 ≤ ∑ u ∈ range n, W t u * y u := by
        refine sum_nonneg fun u _ => mul_nonneg (hp _ _) ?_
        unfold y; split <;> norm_num
      rw [show loss t = 132 by simp [loss,ht']]
      linarith only [hr t,h1,h2]
    have he : H ≤ t ∧ t+H < m := by
      simp only [bad,mem_union,mem_range,mem_Ico] at ht'
      omega
    have hq : bfpQ n e W t (S (t+1)) ≤ (∑ u ∈ range n, W t u * y u) := by
      refine sum_le_sum fun u _ => ?_
      by_cases hu : W t u = 0
      · simp [hu]
      obtain ⟨hlt,hut⟩ := hf t u hu
      have h1 : e u ∈ S (t+1) → e u ∈ S u := fun h => hs hlt h
      have h2 : u < m := hut.trans_lt he.2
      by_cases h : e u ∈ S (t+1)
      · simp [h,y,h2,h1 h]
      · simp only [h,if_false]
        apply mul_nonneg (hp _ _)
        unfold y; split <;> norm_num
    rw [hi t he.1 (by omega)]
    linarith only [hq,hn t]
  have per (t : ℕ) : (if t < m then bfpStep n e W t (S t) (S (t+1)) else 0) ≤
      bfpCost n W x y t - (x t ^ 2 + y t ^ 2)/4 + loss t := by
    by_cases ht : t < m
    · rw [if_pos ht]
      by_cases a : e t ∈ S t
      · have hx : x t = 0 := by simp [x,a]
        have hy : y t = 1 := by simp [y,ht,a]
        rw [bfpCost,hx,hy,bfpStep,if_pos a]
        linarith only [hn t]
      have hy : y t = 0 := by simp [y,a]
      by_cases b : e t ∈ S (t+1)
      · have hx : x t = 1 := by simp [x,ht,a,b]
        rw [bfpCost,hx,hy,bfpStep,if_neg a,if_pos b]
        linarith only [hback t ht,hfront t ht]
      · have hx : x t = 0 := by simp [x,b]
        rw [bfpCost,hx,hy,bfpStep,if_neg a,if_neg b]
        linarith only [hn t]
    · have hx : x t = 0 := by simp [x,ht]
      have hy : y t = 0 := by simp [y,ht]
      rw [if_neg ht,bfpCost,hx,hy]
      linarith only [hn t]
  have H1 := sum_le_sum (s:=range n) fun i _ => per i
  have hsub : (range n).filter (fun t => t < m) = range m := by
    ext t; simp only [mem_filter,mem_range]; omega
  rw [← sum_filter,hsub,sum_add_distrib,sum_sub_distrib,← sum_div,bfpReorder] at H1
  linarith only [H1,hb x y,bh]

private lemma bfpDynamic {d n : ℕ}
    (L : ℕ → Finset (Fin d) → Finset (Fin d) → ℝ) (C : ℝ)
    (hc : ∀ m ≤ n, ∀ S : ℕ → Finset (Fin d), Monotone S →
        ∑ t ∈ range m, L t (S t) (S (t+1)) ≤ C) :
    ∃ f : ℕ → Finset (Fin d) → ℝ,
      (∀ A, 0 ≤ f 0 A) ∧ (∀ t ≤ n, ∀ A, f t A ≤ C) ∧
      ∀ t < n, ∀ A B, A ⊆ B → f t A + L t A B ≤ f (t+1) B := by
  let V (m : ℕ) (A : Finset (Fin d)) : Set ℝ := {z | ∃ S : ℕ → Finset (Fin d),
    Monotone S ∧ S m = A ∧ z = ∑ t ∈ range m, L t (S t) (S (t+1))}
  have he (m A) : (V m A).Nonempty :=
    ⟨_,fun _ => A,monotone_const,rfl,rfl⟩
  have hb (m : ℕ) (hm : m ≤ n) (A) : ∀ z ∈ V m A, z ≤ C := by
    rintro z ⟨S,hs,_,rfl⟩
    exact hc m hm S hs
  refine ⟨fun t A => sSup (V t A), ?_,fun t ht A => csSup_le (he t A) (hb t ht A),?_⟩
  · intro A
    exact le_csSup (show BddAbove (V 0 A) from ⟨C,hb 0 (by omega) A⟩)
      ⟨fun _ => A, monotone_const,rfl,by simp⟩
  · intro t ht A B hab
    apply le_sub_iff_add_le.mp
    apply csSup_le (he t A)
    rintro z ⟨S,hs,hsA,rfl⟩
    apply le_sub_iff_add_le.mpr
    apply le_csSup (show BddAbove (V (t+1) B) from ⟨C,hb (t+1) ht B⟩)
    let T (u : ℕ) := if u ≤ t then S u else B
    have hT : Monotone T := by
      intro u v huv
      unfold T
      split_ifs with h h'
      · exact hs huv
      · exact (hs h).trans (hsA.symm ▸ hab : S t ⊆ B)
      · omega
      · exact le_rfl
    refine ⟨T,hT,by simp [T],?_⟩
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      simp [T,hi'.le,show i+1 ≤ t by omega]
    · simp [T,hsA]

private lemma bfpApply {d : ℕ} (n H : ℕ) (e : ℕ → Fin d)
    (w : ℕ → ℝ) (hw : ∀ t < n, 1/2 ≤ w t ∧ w t ≤ 1)
    (W : ℕ → ℕ → ℝ) (hp : ∀ t u, 0 ≤ W t u)
    (hr : ∀ t, ∑ u ∈ range n, W t u ≤ 1)
    (hc : ∀ u, ∑ t ∈ range n, W t u ≤ 1)
    (R : Fin d → Finset (Fin d))
    (hne : ∀ t < n, ∀ u < n, W t u ≠ 0 → e u ∈ R (e t))
    (hs : ∀ m ≤ n, ∀ S : ℕ → Finset (Fin d), Monotone S →
        ∑ t ∈ range m, bfpStep n e W t (S t) (S (t+1)) ≤ 264*(H:ℝ)) :
    ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
      ∀ k ≤ n, ∀ S : Finset (Fin d),
        |∑ t ∈ range k, if e t ∈ S then s t*w t else 0| ≤ 264*(H:ℝ) + 66*bfCut R S := by
  obtain ⟨f,h0,hb,hm⟩ := bfpDynamic (bfpStep n e W) _ hs
  let F (t A) := f t A + 66*bfCut R A
  have hinit (S) : 0 ≤ F 0 S :=
    add_nonneg (h0 S) (mul_nonneg (by norm_num) (bfCut_nn R S))
  have hstep (t : ℕ) (ht : t < n) (A) :
      F t A ≤ F (t+1) A + if e t ∈ A then w t else 0 := by
    have h := hm t ht A A (Subset.refl _)
    unfold F
    by_cases h1 : e t ∈ A
    · simp only [bfpStep,h1,if_true] at h ⊢
      linarith only [h,(hw t ht).1]
    · simp only [bfpStep,h1,if_false] at h ⊢
      linarith only [h]
  have hpair (t : ℕ) (ht : t < n) (A B) (ha : e t ∈ A) (hB : e t ∈ B) :
      F t (A \ B) + F t (B \ A) + 2*w t ≤ F (t+1) A + F (t+1) B := by
    have h := bfpPair n e W hp hr hc R t (hne t ht) A B ha hB
    have h1 := hm t ht (A \ B) A sdiff_subset
    have h2 := hm t ht (B \ A) B sdiff_subset
    unfold F
    linarith only [h,h1,h2,(hw t ht).2]
  obtain ⟨s,hsg,hwalk⟩ := bfWalk n e w (fun t ht => by linarith [(hw t ht).1]) F hinit hstep hpair
  exact ⟨s,hsg,fun k hk A => (hwalk k hk A).trans (add_le_add_left (hb k hk A) _)⟩

theorem prefix_two_sparse_star_neighbor_cuts :
    ∃ H : ℕ, ∀ (d n : ℕ) (e : ℕ → Fin d) (w : ℕ → ℝ)
      (R : Fin d → Finset (Fin d)),
      (∀ t < n, ∀ u < n, t < u → u ≤ t+H → e u ∈ R (e t)) →
      (∀ t < n, 1/2 ≤ w t ∧ w t ≤ 1) →
      ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
        ∀ k ≤ n, ∀ S : Finset (Fin d),
          |∑ t ∈ range k, if e t ∈ S then s t*w t else 0| ≤ 264*(H:ℝ) +
            66*(∑ i : Fin d, ∑ j ∈ R i, if i ∈ S ↔ j ∈ S then (0:ℝ) else 1) := by
  obtain ⟨H,hW⟩ := prefix_two_sparse_forward_weights
  refine ⟨H,?_⟩
  intro d n e w R he hw
  obtain ⟨W,hp,hf,hr,hc,hi,hb⟩ := hW n
  have hne (t : ℕ) (ht : t < n) (u : ℕ) (hu : u < n) (h : W t u ≠ 0) : e u ∈ R (e t) :=
    he t ht u hu (hf t u h).1 (hf t u h).2
  exact bfpApply n H e w hw W hp hr hc R hne (bfpPath n H e W hp hf hr hi hb)
