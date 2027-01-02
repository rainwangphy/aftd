import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFourListRank
import AFTD.Kb.Tcs.UlamGapCap
import AFTD.Kb.Tcs.UlamSaturatedAdjacency
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_end_rank

Topic: combinatorics   Node: c3c3e31c6a00

Provenance: original. Related work: OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Use the marked-gap count and rigidity criterion from IN-4026. For the four-list comparison and two endpoint tests see state/campaigns/ulam_three_anticode/rank-lists.md.

For n≥3, distinct labels x and y, take a permutation family F and assume explicitly Anti F (n−3), meaning every pair of members shares a triple in order. Assume also URankEnds.Ends F x y. This requires at least one hit in F at each x-first reversal pair and at each y-last reversal pair, reversing the other n−1 letters. Then 2(n+1)|F| plus twice the sum of pos w x over w in F is at most (n+1) times n descending n−3 plus twice the sum of pos w y over w in F.
-/

open Finset UBound UStar ULay UBnd

namespace URankEnds
open scoped List Classical

variable {n : ℕ} {F : Fam n} {x y z : Fin n} {A B C D E L R T V : Row n}

def Ends (F : Fam n) (x y : Fin n) : Prop :=
  (∀ V : Row n, nice (x :: V) → hit F (x :: V) ∨ hit F (x :: V.reverse)) ∧
  (∀ V : Row n, nice (V ++ [y]) → hit F (V ++ [y]) ∨ hit F (V.reverse ++ [y]))

-- The lists on each side of an endpoint can be interleaved when moving it outward.
private lemma pushFirst (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (p : hit F (A ++ [x] ++ B)) (a : A <+ V) (b : B <+ V)
    (e : (A ++ B).Perm V) : hit F ([x] ++ V) := by
  have nv : nice ([x] ++ V) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro i
    have t := e.count_eq i
    simp only [List.count_append] at t ⊢
    omega
  rcases h.1 V nv with w | w
  · exact w
  exfalso
  apply ULay.exclude hn ha p (show hit F ([x] ++ V.reverse) from w)
  refine ⟨A ++ [x], B, List.sublist_append_left _ _, List.sublist_append_right _ _, ?_, ?_, ?_⟩
  · simpa only [List.reverse_append, List.reverse_singleton] using a.reverse.append_left [x]
  · exact b.reverse.trans (List.sublist_append_right _ _)
  · intro i hi
    exact List.mem_append.mp hi

private lemma pushLast (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (p : hit F (A ++ [y] ++ B)) (a : A <+ V) (b : B <+ V)
    (e : (A ++ B).Perm V) : hit F (V ++ [y]) := by
  have nv : nice (V ++ [y]) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro i
    have t := e.count_eq i
    simp only [List.count_append] at t ⊢
    omega
  rcases h.2 V nv with w | w
  · exact w
  exfalso
  apply ULay.exclude hn ha p w
  refine ⟨A, [y] ++ B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc]
    exact List.sublist_append_left _ _
  · rw [List.append_assoc]
    exact List.sublist_append_right _ _
  · exact a.reverse.trans (List.sublist_append_left _ _)
  · simpa only [List.reverse_append, List.reverse_singleton] using b.reverse.append_right [y]
  · intro i hi
    rw [List.append_assoc] at hi
    exact List.mem_append.mp hi

private def ballot (F : Fam n) (x y : Fin n) (A B : Row n) : Prop :=
  hit F (A ++ [x] ++ B.reverse ++ [y])

private lemma collectEnds (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (p : hit F (row x y A B.reverse C)) : ballot F x y (A ++ C) B := by
  unfold ballot
  refine pushLast (A := A ++ [x] ++ B.reverse) (B := C) hn ha h p ?_ ?_ ?_
  · exact ((List.sublist_append_left A C).append_right [x]).append_right _
  · exact ((List.sublist_append_right A C).trans (List.sublist_append_left _ [x])).trans
      (List.sublist_append_left _ _)
  · apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_append]
    omega

private lemma ballotFirst (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (p : ballot F x y A B) : hit F ([x] ++ B.reverse ++ [y] ++ A) := by
  have q : hit F (A ++ [x] ++ (B.reverse ++ [y])) := by
    simpa only [ballot, List.append_assoc] using p
  have w := pushFirst (V := B.reverse ++ [y] ++ A) hn ha h q
    (List.sublist_append_right _ _) (List.sublist_append_left _ _)
    (by apply List.perm_iff_count.mpr; intro i; simp only [List.count_append]; omega)
  simpa only [List.append_assoc] using w

-- Moving one letter from either end of the first list allows insertion anywhere
-- in the second list, preserving the order of the remaining letters.
private lemma moveHead (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (p : ballot F x y (z :: A) B) (u : B <+ D) (v : (z :: B).Perm D) :
    ballot F x y A D := by
  have nz : [z] <+ D.reverse :=
    List.singleton_sublist.mpr (List.mem_reverse.mpr (v.subset List.mem_cons_self))
  have q : hit F ((z :: A) ++ [x] ++ (B.reverse ++ [y])) := by
    simpa only [ballot, List.append_assoc] using p
  have w : hit F ([x] ++ (D.reverse ++ [y] ++ A)) := by
    refine pushFirst hn ha h q ?_ ?_ ?_
    · exact (nz.trans (List.sublist_append_left _ [y])).append_right A
    · exact (u.reverse.append_right [y]).trans (List.sublist_append_left _ _)
    · apply List.perm_iff_count.mpr
      intro i
      have t := v.count_eq i
      simp only [List.count_append, List.count_reverse, List.count_cons] at t ⊢
      omega
  have w' : hit F (row x y [] D.reverse A) := by
    simpa only [row, List.nil_append, List.append_assoc] using w
  exact collectEnds hn ha h w'

private lemma moveTail (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (p : ballot F x y (A ++ [z]) B) (u : B <+ D) (v : (z :: B).Perm D) :
    ballot F x y A D := by
  have nz : [z] <+ D.reverse :=
    List.singleton_sublist.mpr (List.mem_reverse.mpr (v.subset List.mem_cons_self))
  unfold ballot
  refine pushLast (A := [x] ++ B.reverse) (B := A ++ [z]) hn ha h
    (ballotFirst hn ha h p) ?_ ?_ ?_
  · simpa only [List.append_assoc] using
      (u.reverse.append_left [x]).trans (List.sublist_append_right A _)
  · simpa only [List.append_assoc] using
      (nz.trans (List.sublist_append_right [x] _)).append_left A
  · apply List.perm_iff_count.mpr
    intro i
    have t := v.count_eq i
    simp only [List.count_append, List.count_reverse, List.count_cons, List.count_nil] at t ⊢
    omega

private lemma extendSublist (u : B <+ T) (more : B.count z < T.count z) :
    ∃ D : Row n, B <+ D ∧ D <+ T ∧ (z :: B).Perm D := by
  induction u with
  | slnil => exact (lt_irrefl _ more).elim
  | cons a q ih =>
    by_cases e : a = z
    · subst a
      exact ⟨_, List.sublist_cons_self _ _, .cons_cons z q, .refl _⟩
    rw [List.count_cons_of_ne e] at more
    obtain ⟨D, s, t, v⟩ := ih more
    exact ⟨D, s, t.cons a, v⟩
  | cons_cons a q ih =>
    obtain ⟨D, s, t, v⟩ := ih (by simp only [List.count_cons] at more; omega)
    exact ⟨a :: D, .cons_cons a s, .cons_cons a t, (List.Perm.swap a z _).trans (.cons a v)⟩

private lemma trimTail (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (target : nice (E ++ [x] ++ T.reverse ++ [y]))
    (p : ballot F x y (E ++ R) B) (u : B <+ T) : ballot F x y E T := by
  induction R using List.reverseRecOn generalizing B with
  | nil =>
    have e := ((ULay.hit.nice p).trans target.symm).length_eq
    simp only [List.length_append, List.length_reverse, List.length_nil] at e
    have eq := u.length_eq.mp (by omega)
    simpa only [List.append_nil, eq] using p
  | append_singleton R z ih =>
    have more : B.count z < T.count z := by
      have t := ((ULay.hit.nice p).trans target.symm).count_eq z
      simp only [List.count_append, List.count_reverse, List.count_cons_self, List.count_nil] at t
      omega
    obtain ⟨D, s, t, v⟩ := extendSublist u more
    have p' : ballot F x y ((E ++ R) ++ [z]) B := by
      simpa only [List.append_assoc] using p
    exact ih (moveTail hn ha h p' s v) t

private lemma trimBoth (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (target : nice (E ++ [x] ++ T.reverse ++ [y]))
    (p : ballot F x y (L ++ E ++ R) B) (u : B <+ T) : ballot F x y E T := by
  induction L generalizing B with
  | nil => exact trimTail hn ha h target p u
  | cons z L ih =>
    have more : B.count z < T.count z := by
      have t := ((ULay.hit.nice p).trans target.symm).count_eq z
      simp only [List.count_append, List.count_reverse, List.count_cons_self] at t
      omega
    obtain ⟨D, s, t, v⟩ := extendSublist u more
    have p' : ballot F x y (z :: (L ++ E ++ R)) B := by
      simpa only [List.cons_append] using p
    exact ih (moveHead hn ha h p' s v) t

private lemma oppositeBallots (hn : 3 ≤ n) (ha : Anti F (n-3))
    (p : ballot F x y A B) (q : ballot F x y B A) : False := by
  unfold ballot at p q
  apply ULay.exclude hn ha p q
  refine ⟨A ++ [x] ++ B.reverse, [y], List.sublist_append_left _ _,
    List.sublist_append_right _ _, ?_, ?_, fun _ hi => List.mem_append.mp hi⟩
  · simpa only [List.reverse_append, List.reverse_reverse, List.reverse_singleton,
      List.append_assoc] using List.sublist_append_left (B ++ [x] ++ A.reverse) [y]
  · simpa only [List.reverse_singleton] using List.sublist_append_right (B ++ [x] ++ A.reverse) [y]

lemma incompatible {x y : Fin n} {F : Fam n} (hn : 3 ≤ n) (xy : x ≠ y)
    (ha : Anti F (n-3)) (h : Ends F x y) {A B C D E G : Row n}
    (hit1 : hit F (row x y A B.reverse C)) (hit2 : hit F (row x y D E.reverse G))
    (one : ∃ L R, A ++ C = L ++ E ++ R) (two : B <+ (D ++ G)) : False := by
  obtain ⟨L, R, eq⟩ := one
  have p := collectEnds hn ha h hit1
  have q := collectEnds hn ha h hit2
  rw [eq] at p
  have target : nice (E ++ [x] ++ (D ++ G).reverse ++ [y]) := by
    refine List.Perm.trans ?_ (ULay.hit.nice q)
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_append, List.count_reverse]
    omega
  exact oppositeBallots hn ha (trimBoth hn ha h target p two) q

private lemma allBetween (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (nv : nice ([x] ++ V ++ [y])) : hit F ([x] ++ V ++ [y]) := by
  rcases h.2 ([x] ++ V) nv with p | p
  · exact p
  have q : ballot F x y V.reverse [] := by
    simpa only [ballot, List.reverse_append, List.reverse_singleton, List.reverse_nil,
      List.append_nil] using p
  have target : nice ([] ++ [x] ++ V.reverse.reverse ++ [y]) := by
    simpa only [List.nil_append, List.reverse_reverse] using nv
  have t := trimTail (E := []) (R := V.reverse) hn ha h target q
    (List.nil_sublist V.reverse)
  exact (oppositeBallots hn ha q t).elim

private lemma wrongDirection (hn : 3 ≤ n) (ha : Anti F (n-3)) (h : Ends F x y)
    (p : hit F (row y x A B C)) : False := by
  let T := A ++ B ++ C
  have nv : nice ([x] ++ T.reverse ++ [y]) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro i
    simp only [T, row, List.count_append, List.count_reverse]
    omega
  apply ULay.exclude hn ha p (allBetween hn ha h nv)
  refine ⟨T, [y,x], ?_, ?_, ?_, ?_, ?_⟩
  · exact (((List.sublist_append_left A [y]).append_right B).trans
      (List.sublist_append_left _ [x])).append_right C
  · exact (((List.sublist_append_right A [y]).trans
      (List.sublist_append_left _ B)).append_right [x]).trans
      (List.sublist_append_left _ C)
  · exact (List.sublist_append_right [x] T.reverse).trans (List.sublist_append_left _ [y])
  · exact (List.sublist_append_left [x] T.reverse).append_right [y]
  · intro i hi
    simp only [T, row, List.mem_append, List.mem_cons, List.not_mem_nil] at hi ⊢
    tauto

lemma orient {x y : Fin n} {F : Fam n} (hn : 3 ≤ n) (xy : x ≠ y)
    (ha : Anti F (n-3)) (h : Ends F x y) : ∀ w ∈ F, pos w x < pos w y := by
  intro w hw
  have mem (i : Fin n) : i ∈ line w := (line_perm w).symm.subset (List.mem_finRange _)
  obtain ⟨L, R, e⟩ := List.append_of_mem (mem x)
  have ey := mem y
  rw [e, List.mem_append, List.mem_cons] at ey
  rcases ey with yl | eq | yr
  · obtain ⟨A, B, d⟩ := List.append_of_mem yl
    have p : hit F (row y x A B R) := ⟨w, hw, by simp [e, d, row]⟩
    exact (wrongDirection hn ha h p).elim
  · exact (xy eq.symm).elim
  · have pw : (line w).Pairwise (fun i j => pos w i < pos w j) := by
      rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
      intro i j hij
      simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp hij)
    rw [e] at pw
    exact (List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 y yr

end URankEnds

open Finset UBound UStar ULay UBnd URankPack URankEnds
open scoped List
set_option maxHeartbeats 1500000

theorem ulam_end_rank {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (xy : x ≠ y)
    (F : Fam n) (ha : Anti F (n-3)) (ends : Ends F x y) :
    2 * (n+1) * F.card + 2 * (∑ w ∈ F, pos w x) ≤
      (n+1)*n.descFactorial (n-3) + 2 * (∑ w ∈ F, pos w y) := by
  refine ulam_four_list_rank hn xy F ?_
  intro b _ i il j jl lt hi hj
  have ol : j < 4 := by
    by_contra! bad
    have no (a b c : Row n) : ¬ hit F (row y x a b c) := wrongDirection hn ha ends
    interval_cases j <;> exact no _ _ _ hj
  have h4 : i < 4 := lt.trans ol
  interval_cases i <;> interval_cases j <;> first | omega | skip
  · change hit F (row x y (b.u ++ b.w) b.z.reverse b.v) at hi
    change hit F (row x y b.z b.u.reverse (b.v ++ b.w)) at hj
    refine incompatible hn xy ha ends hi hj ⟨[],b.w ++ b.v,?_⟩ ?_
    · simp only [List.nil_append,List.append_nil,List.append_assoc]
    rw [show b.z ++ (b.v ++ b.w) = ([]) ++ b.z ++ (b.v ++ b.w) by simp [List.append_assoc]]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · change hit F (row x y (b.u ++ b.w) b.z.reverse b.v) at hi
    change hit F (row x y b.v b.w.reverse (b.u ++ b.z)) at hj
    refine incompatible hn xy ha ends hi hj ⟨b.u,b.v,?_⟩ ?_
    · simp only [List.nil_append,List.append_nil,List.append_assoc]
    rw [show b.v ++ (b.u ++ b.z) = (b.v ++ b.u) ++ b.z ++ ([]) by simp [List.append_assoc]]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · change hit F (row x y (b.u ++ b.w) b.z.reverse b.v) at hi
    change hit F (row x y (b.w ++ b.z) b.v.reverse b.u) at hj
    refine incompatible hn xy ha ends hi hj ⟨b.u ++ b.w,[],?_⟩ ?_
    · simp only [List.nil_append,List.append_nil,List.append_assoc]
    rw [show (b.w ++ b.z) ++ b.u = (b.w) ++ b.z ++ (b.u) by simp [List.append_assoc]]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · change hit F (row x y b.z b.u.reverse (b.v ++ b.w)) at hi
    change hit F (row x y b.v b.w.reverse (b.u ++ b.z)) at hj
    refine incompatible hn xy ha ends hi hj ⟨b.z ++ b.v,[],?_⟩ ?_
    · simp only [List.nil_append,List.append_nil,List.append_assoc]
    rw [show b.v ++ (b.u ++ b.z) = (b.v) ++ b.u ++ (b.z) by simp [List.append_assoc]]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · change hit F (row x y b.z b.u.reverse (b.v ++ b.w)) at hi
    change hit F (row x y (b.w ++ b.z) b.v.reverse b.u) at hj
    refine incompatible hn xy ha ends hi hj ⟨b.z,b.w,?_⟩ ?_
    · simp only [List.nil_append,List.append_nil,List.append_assoc]
    rw [show (b.w ++ b.z) ++ b.u = (b.w ++ b.z) ++ b.u ++ ([]) by simp [List.append_assoc]]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · change hit F (row x y b.v b.w.reverse (b.u ++ b.z)) at hi
    change hit F (row x y (b.w ++ b.z) b.v.reverse b.u) at hj
    refine incompatible hn xy ha ends hi hj ⟨[],b.u ++ b.z,?_⟩ ?_
    · simp only [List.nil_append,List.append_nil,List.append_assoc]
    rw [show (b.w ++ b.z) ++ b.u = ([]) ++ b.w ++ (b.z ++ b.u) by simp [List.append_assoc]]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
