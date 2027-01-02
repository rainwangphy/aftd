import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_saturated_adjacency

Topic: combinatorics   Node: 61c00b4969e6

Provenance: original. Related work: IN-3974, OP-4544. Conditional common-length-three case of Conjecture 1 of arXiv:2403.02276 and the fixed length question in Section 6 of arXiv:2612.40620. See state/campaigns/ulam_three_anticode/saturated.md. Uses the two reversed lists of ulam_three_two_orders and their concatenation from ulam_layout_rigidity.

Let n be a natural number at least three. Let F be a family of permutations of n labels satisfying UBound.Anti F (n-3), meaning that any two members share an ordered subsequence of length at least three. Fix two distinct labels x and y in Fin n. Assume UBnd.sat F x y. This says that for every pair of lists A,C of labels for which A followed by x, y and then C is a permutation of all n labels, F contains either that permutation or the one formed by reversing C, appending x then y, and then appending the reverse of A. Suppose also that n.descFactorial (n-3), which is n!/6, is at most F.card. Then there exists a label z in Fin n distinct from both x and y, and there exists a permutation a of the n labels, such that F equals UBound.cylinder a with free set all labels other than x,y,z. The defining permutation a is existentially quantified with no further restriction.
-/

namespace UBnd
open UBound UStar ULay Finset
open scoped List Classical
variable {n : ℕ} {F : Fam n} {x y : Fin n} {A B C D : Row n}
def row (x y : Fin n) (A B C : Row n) : Row n := A ++ [x] ++ B ++ [y] ++ C
def win (F : Fam n) (x y : Fin n) (A C : Row n) : Prop := hit F (row x y A [] C)
def sat (F : Fam n) (x y : Fin n) : Prop :=
  ∀ A C, nice (row x y A [] C) → win F x y A C ∨ win F x y C.reverse A.reverse

structure Rule (F : Fam n) (x y : Fin n) : Prop where
  before : ∀ A B C, ¬ hit F (row y x A B C)
  move : ∀ {A B C D : Row n}, hit F (row x y A (B ++ C) D) → win F x y (A ++ B) (C ++ D)
  other : ∀ {A C : Row n}, nice (row x y A [] C) → (win F x y A C ↔ ¬ win F x y C A)
  perm : ∀ {A B C D : Row n}, win F x y A C → A.Perm B → C.Perm D → win F x y B D

def FullTurn (F : Fam n) (x y : Fin n) : Prop :=
  ∀ A B C, nice (row x y A B C) →
    hit F (row x y A B C) ∨ hit F (row x y B C A) ∨ hit F (row x y C A B)

private lemma rev_flip (A : Row n) : Flip A A.reverse :=
  ⟨A,[],.refl _,List.nil_sublist _,.refl _,List.nil_sublist _,fun _ h => .inl h⟩

private lemma bond_flip (x y : Fin n) (p : Flip A B.reverse) (q : Flip C D.reverse) :
    Flip (row x y A [] C) (row x y D.reverse [] B.reverse) := by
  have mid : Flip [x,y] [x,y] := by simpa using flip_adj [] [] x y
  simpa [row,List.append_assoc] using flip_append (flip_append p mid) q

private lemma carry_win (hn : 3 ≤ n) (ha : Anti F (n-3)) (hs : sat F x y)
    (p : win F x y A C) (ab : A.Perm B) (cd : C.Perm D)
    (u : Flip A B.reverse) (v : Flip C D.reverse) : win F x y B D := by
  have nv : nice (row x y B [] D) := by
    refine List.Perm.trans ?_ (ULay.hit.nice p)
    exact (((ab.symm.append_right [x]).append_right []).append_right [y]).append cd.symm
  rcases hs B D nv with w|w
  · exact w
  exact (ULay.exclude hn ha p w (bond_flip x y u v)).elim

private lemma follow_swaps (P : Row n → Prop)
    (step : ∀ {L R : Row n}, P L → L.Perm R → Flip L R.reverse → P R)
    (ab : A.Perm B) (T : Row n) (p : P (T ++ A)) : P (T ++ B) := by
  induction ab generalizing T with
  | nil => exact p
  | cons z _ ih =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      ih (T ++ [z]) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using p)
  | swap u v r => exact step p ((List.Perm.swap _ _ _).append_left T) (flip_adj _ _ _ _)
  | trans _ _ a b => exact b _ (a _ p)

private lemma perm_win (hn : 3 ≤ n) (ha : Anti F (n-3)) (hs : sat F x y)
    (p : win F x y A C) (ab : A.Perm B) (cd : C.Perm D) : win F x y B D := by
  have w : win F x y B C :=
    follow_swaps (fun L => win F x y L C)
      (fun h t g => carry_win hn ha hs h t (.refl _) g (rev_flip _)) ab [] p
  exact follow_swaps (win F x y B)
    (fun h t g => carry_win hn ha hs h (.refl _) t (rev_flip _) g) cd [] w

private lemma other_win (hn : 3 ≤ n) (ha : Anti F (n-3)) (hs : sat F x y)
    (h : nice (row x y A [] C)) : win F x y A C ↔ ¬ win F x y C A := by
  constructor
  · intro p q
    have r := perm_win hn ha hs q (List.reverse_perm _).symm (List.reverse_perm _).symm
    exact ULay.exclude hn ha p r (bond_flip x y (rev_flip A) (rev_flip C))
  intro q
  rcases hs A C h with p|p
  · exact p
  exact (q (perm_win hn ha hs p (List.reverse_perm _) (List.reverse_perm _))).elim

private lemma before_hit (hn : 3 ≤ n) (ha : Anti F (n-3)) (hs : sat F x y)
    (A B C : Row n) : ¬ hit F (row y x A B C) := by
  intro p
  let S := A ++ B ++ C
  have ord : S <+ row y x A B C :=
    (((List.sublist_append_left A [y]).append_right B).trans
      (List.sublist_append_left _ [x])).append_right C
  have marks : [y,x] <+ row y x A B C :=
    (((List.sublist_append_right A [y]).trans
      (List.sublist_append_left _ B)).append_right [x]).trans
        (List.sublist_append_left _ C)
  have bad (L : Row n) (q : hit F L) (a : S.reverse <+ L) (b : [x,y] <+ L) : False := by
    apply ULay.exclude hn ha p q
    refine ⟨S,[y,x],ord,marks,a,b,?_⟩
    intro i hi
    simp only [S,row,List.mem_append,List.mem_cons,List.not_mem_nil] at hi ⊢
    tauto
  have nv : nice (row x y [] [] S.reverse) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro z
    simp only [S,row,List.count_append,List.count_reverse,List.count_cons,List.count_nil]
    omega
  rcases hs [] S.reverse nv with q|q
  · exact bad _ q (List.sublist_append_right _ _) (by simp [row])
  have q' : win F x y S.reverse [] :=
    perm_win hn ha hs q (List.reverse_perm S.reverse) (.refl _)
  apply bad _ q'
  · simp [row,List.append_assoc]
  · simp [row,List.append_assoc]

private lemma move_flip (A B C D : Row n) (x y : Fin n) :
    Flip (row x y A (B ++ C) D) (row x y (C ++ D).reverse [] (A ++ B).reverse) := by
  refine ⟨A ++ [x] ++ C,B ++ [y] ++ D,?_,?_,?_,?_,?_⟩
  · exact (((List.sublist_append_right B C).append_left (A ++ [x])).trans
      (List.sublist_append_left _ [y])).trans (List.sublist_append_left _ D)
  · exact (((List.sublist_append_left B C).trans
      (List.sublist_append_right (A ++ [x]) _)).append_right [y]).append_right D
  · have t := ((List.sublist_append_right D.reverse C.reverse).append_right [x]).append
      (List.sublist_append_right ([y] ++ B.reverse) A.reverse)
    simpa only [row,List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_nil,
      List.append_assoc,List.cons_append,List.nil_append] using t
  · have t := (((List.sublist_append_left D.reverse C.reverse).trans
      (List.sublist_append_left _ [x])).append_right [y]).append
        (List.sublist_append_left B.reverse A.reverse)
    simpa only [row,List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_nil,
      List.append_assoc,List.cons_append,List.nil_append] using t
  · intro i hi
    simp only [row,List.mem_append] at hi ⊢
    tauto

private lemma move_win (hn : 3 ≤ n) (ha : Anti F (n-3)) (hs : sat F x y)
    (p : hit F (row x y A (B ++ C) D)) : win F x y (A ++ B) (C ++ D) := by
  have nv : nice (row x y (A ++ B) [] (C ++ D)) := by
    refine List.Perm.trans ?_ p.nice
    apply List.perm_iff_count.mpr
    intro z
    simp only [row,List.count_append,List.count_nil]
    omega
  rcases hs _ _ nv with q|q
  · exact q
  exact (ULay.exclude hn ha p q (move_flip A B C D x y)).elim

lemma rules (hn : 3 ≤ n) (ha : Anti F (n-3)) (hs : sat F x y) : Rule F x y :=
  ⟨before_hit hn ha hs,move_win hn ha hs,other_win hn ha hs,perm_win hn ha hs⟩

private abbrev Cuts (n : ℕ) := Row n × Row n × Row n

private def readCuts (x y : Fin n) (t : Cuts n) : Row n :=
  row x y t.1 t.2.1 t.2.2

private def signedCuts (x y : Fin n) (b : Bool) (t : Cuts n) : Row n :=
  if b then readCuts y x t else readCuts x y t

private def rotateCuts (i : Fin 3) (t : Cuts n) : Cuts n :=
  if i = 0 then t else if i = 1 then (t.2.1,t.2.2,t.1) else (t.2.2,t.1,t.2.1)

private lemma rotate_three (i : Fin 3) (t : Cuts n) :
    rotateCuts i (rotateCuts i (rotateCuts i t)) = t := by
  fin_cases i <;> rfl

private lemma signed_nice {t : Cuts n} (h : nice (readCuts x y t)) (i : Fin 3) (b : Bool) :
    nice (signedCuts x y b (rotateCuts i t)) := by
  apply List.Perm.trans _ h
  apply List.perm_iff_count.mpr
  intro z
  unfold signedCuts rotateCuts
  split_ifs <;> simp only [readCuts, row, List.count_append, List.count_cons, List.count_nil] <;>
    omega

private lemma split_cuts (xy : x ≠ y) (r : Rule F x y) (v : ↥F) :
    ∃ t : Cuts n, line v.val = readCuts x y t := by
  have all (i : Fin n) : i ∈ line v.val := (line_perm _).symm.subset (List.mem_finRange _)
  obtain ⟨L,R,h⟩ := List.append_of_mem (all x)
  have hy := all y
  rw [h,List.mem_append,List.mem_cons] at hy
  rcases hy with hy | hy | hy
  · obtain ⟨P,Q,e⟩ := List.append_of_mem hy
    exfalso
    apply r.before P Q R
    exact ⟨v.val,v.property,by rw [h,e]; simp [row]⟩
  · exact (xy hy.symm).elim
  · obtain ⟨P,Q,e⟩ := List.append_of_mem hy
    exact ⟨(L,P,Q),by rw [h,e]; simp [readCuts,row]⟩

private lemma separate_cuts (x : Fin n) (eq : A ++ x :: B = C ++ x :: D)
    (nd : (A ++ x :: B).Nodup) : A = C ∧ B = D := by
  have nd' : (C ++ x :: D).Nodup := eq ▸ nd
  have na : x ∉ A := fun h => List.disjoint_of_nodup_append nd h (by simp)
  have nc : x ∉ C := fun h => List.disjoint_of_nodup_append nd' h (by simp)
  have len := congrArg (List.idxOf x) eq
  simp only [List.idxOf_append_of_notMem na, List.idxOf_append_of_notMem nc,
    List.idxOf_cons_self, Nat.add_zero] at len
  obtain ⟨e,f⟩ := List.append_inj eq len
  exact ⟨e,(List.cons.inj f).2⟩

private lemma read_inj {s t : Cuts n} {w : Word n}
    (h : line w = readCuts x y s) (k : line w = readCuts x y t) : s = t := by
  have eq := h.symm.trans k
  have nd := (line_perm w).symm.nodup (List.nodup_finRange _)
  rw [h] at nd
  simp only [readCuts, row, List.append_assoc, List.cons_append, List.nil_append] at eq nd
  obtain ⟨a,p⟩ := separate_cuts x eq nd
  have nd' := (List.nodup_cons.mp (List.Nodup.of_append_right nd)).2
  obtain ⟨b,c⟩ := separate_cuts y p nd'
  exact Prod.ext a (Prod.ext b c)

private lemma read_order {s : Cuts n} {w : Word n}
    (h : line w = readCuts x y s) : pos w x < pos w y := by
  have pw : (line w).Pairwise (fun i j => pos w i < pos w j) := by
    rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
    intro i j le
    simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp le)
  rw [h] at pw
  simp only [readCuts,row,List.append_assoc,List.cons_append,List.nil_append] at pw
  exact (List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 y (by simp)

private lemma signed_inj {s t : Cuts n} {b c : Bool} {w : Word n}
    (h : line w = signedCuts x y b s) (k : line w = signedCuts x y c t) :
    b = c ∧ s = t := by
  cases b <;> cases c <;> simp only [signedCuts, Bool.false_eq_true, if_false, if_true] at h k
  · exact ⟨rfl,read_inj h k⟩
  · exact (lt_asymm (read_order h) (read_order k)).elim
  · exact (lt_asymm (read_order h) (read_order k)).elim
  · exact ⟨rfl,read_inj h k⟩

-- Moving the middle list to opposite ends in consecutive rotations gives
-- two complementary winning lists, which the rule forbids.
private lemma turn_excludes (r : Rule F x y)
    (h : hit F (row x y A B C)) (k : hit F (row x y B C A)) : False := by
  have p : win F x y A (B ++ C) := by
    simpa using r.move (A:=A) (B:=[]) (C:=B) (D:=C) h
  have q : win F x y (B ++ C) A := by
    apply r.move (A:=B) (B:=C) (C:=[]) (D:=A)
    simpa using k
  exact (r.other (hit.nice p)).mp p q

private lemma only_turn (r : Rule F x y) {i j : Fin 3} {t : Cuts n}
    (p : hit F (readCuts x y (rotateCuts i t))) (q : hit F (readCuts x y (rotateCuts j t))) :
    i = j := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (turn_excludes r p q).elim | exact (turn_excludes r q p).elim

private abbrev TurnCode (F : Fam n) := Bool × Fin 3 × ↥F

private lemma turn_onto (hk : n.descFactorial (n-3) ≤ F.card) (hn : 3 ≤ n)
    (f : TurnCode F → Word n) (inj : Function.Injective f) : Function.Surjective f := by
  have ce : Fintype.card (TurnCode F) = Fintype.card (Word n) := by
    apply le_antisymm (Fintype.card_le_of_injective f inj)
    simp only [TurnCode, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, Word, Fintype.card_perm]
    have g := Nat.factorial_mul_descFactorial (Nat.sub_le n 3)
    rw [Nat.sub_sub_self hn, show Nat.factorial 3 = 6 by decide] at g
    omega
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,ce⟩).2

lemma full_turn (xy : x ≠ y) (r : Rule F x y) (hk : n.descFactorial (n-3) ≤ F.card)
    (hn : 3 ≤ n) : FullTurn F x y := by
  choose gaps spec using split_cuts xy r
  let encode (z : TurnCode F) := rotateCuts z.2.1 (rotateCuts z.2.1 (gaps z.2.2))
  have dec (z : TurnCode F) : line z.2.2.val = readCuts x y (rotateCuts z.2.1 (encode z)) := by
    rw [spec, show rotateCuts z.2.1 (encode z) = gaps z.2.2 from rotate_three _ _]
  have mem (z : TurnCode F) : hit F (readCuts x y (rotateCuts z.2.1 (encode z))) :=
    ⟨z.2.2.val,z.2.2.property,dec z⟩
  have valid (z : TurnCode F) : nice (signedCuts x y z.1 (encode z)) := by
    have h : nice (readCuts x y (gaps z.2.2)) := by rw [← spec]; exact line_perm _
    have k : nice (readCuts x y (rotateCuts z.2.1 (gaps z.2.2))) :=
      signed_nice h z.2.1 false
    exact signed_nice k z.2.1 z.1
  choose f hf using fun z => line_surj (valid z)
  have inj : Function.Injective f := by
    intro z u he
    have hz := hf z
    rw [he] at hz
    obtain ⟨bit,eq⟩ := signed_inj hz (hf u)
    have mz := mem z
    rw [eq] at mz
    have ij := only_turn r mz (mem u)
    have a := dec z
    rw [ij,eq,← dec u] at a
    exact Prod.ext bit (Prod.ext ij (Subtype.ext (line_inj a)))
  intro A B C niceABC
  obtain ⟨w,hw⟩ := line_surj niceABC
  obtain ⟨z,rfl⟩ := turn_onto hk hn f inj w
  have hw' : line (f z) = signedCuts x y false (A,B,C) := hw
  have hz := mem z
  rw [(signed_inj (hf z) hw').2] at hz
  generalize z.2.1 = i at hz
  fin_cases i
  · exact Or.inl hz
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr hz)

private lemma pivot_change (g : Row n → Row n → Prop) (A B : Row n)
    (first : ¬g A B) (last : g (A ++ B) []) :
    ∃ U z V, A ++ B = U ++ z :: V ∧ ¬g U (z :: V) ∧ g (U ++ [z]) V := by
  induction B generalizing A with
  | nil => exact (first (by simpa using last)).elim
  | cons z B ih =>
    by_cases h : g (A ++ [z]) B
    · exact ⟨A, z, B, rfl, first, h⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        ih (A ++ [z]) h (by simpa using last)

private lemma pivot_nice {L : Row n} (v : nice (row x y L [] []))
    (h : A ++ B ++ C = L) : nice (row x y A B C) := by
  subst L
  refine List.Perm.trans ?_ v
  apply List.perm_iff_count.mpr
  intro t
  simp only [row, List.count_append, List.count_nil]
  omega

private lemma pivot_move (r : Rule F x y) (w : hit F (row x y A B C)) :
    win F x y A (B ++ C) ∧ ¬win F x y C (A ++ B) := by
  have l : win F x y A (B ++ C) := by
    simpa using r.move (A := A) (B := []) (C := B) (D := C) w
  have u : win F x y (A ++ B) C :=
    r.move (A := A) (B := B) (C := []) (D := C) (by simpa using w)
  exact ⟨l, (r.other (hit.nice u)).mp u⟩

private lemma pivot_turn (r : Rule F x y) (h : FullTurn F x y)
    (v : nice (row x y A B C))
    (eq : win F x y A (B ++ C) ↔ win F x y C (A ++ B)) :
    win F x y B (C ++ A) ↔ ¬win F x y A (B ++ C) := by
  rcases h A B C v with w | w | w
  · obtain ⟨p, q⟩ := pivot_move r w
    exact (q (eq.mp p)).elim
  · obtain ⟨p, q⟩ := pivot_move r w
    exact iff_of_true p q
  · obtain ⟨p, q⟩ := pivot_move r w
    exact iff_of_false q (not_not.mpr (eq.mpr p))

lemma pivot (r : Rule F x y) (h : FullTurn F x y) {L : Row n}
    (v : nice (row x y L [] [])) :
    ∃ z ∈ L, (win F x y [z] (L.erase z) ↔ win F x y L []) := by
  have opp := r.other v
  have first : ¬ (win F x y [] L ↔ win F x y L []) := by tauto
  obtain ⟨A,z,B,hL,ha,hb⟩ := pivot_change
    (fun U V => win F x y U V ↔ win F x y L []) [] L first Iff.rfl
  change L = A ++ z :: B at hL
  change ¬ (win F x y A (z :: B) ↔ win F x y L []) at ha
  change win F x y (A ++ [z]) B ↔ win F x y L [] at hb
  have c : nice (row x y (A ++ [z]) [] B) := pivot_nice v (by simpa using hL.symm)
  have opp' := r.other c
  have eq : win F x y A ([z] ++ B) ↔ win F x y B (A ++ [z]) := by
    change win F x y A (z :: B) ↔ _
    tauto
  have w := pivot_turn r h (pivot_nice v (by simpa using hL.symm)) eq
  have ans : win F x y [z] (B ++ A) ↔ win F x y L [] :=
    w.trans (by change ¬win F x y A (z :: B) ↔ _; tauto)
  have p : ((z :: B) ++ A).Perm L := by rw [hL]; exact List.perm_append_comm
  have pe : (B ++ A).Perm (L.erase z) := by simpa using p.erase z
  refine ⟨z, by rw [hL]; simp, ?_⟩
  exact Iff.trans ⟨fun u => r.perm u (List.Perm.refl _) pe.symm,
    fun u => r.perm u (List.Perm.refl _) pe⟩ ans

private lemma basicPerm : (row x y A B C).Perm ([x,y] ++ (A ++ B ++ C)) := by
  apply List.perm_iff_count.mpr
  intro t
  simp only [row, List.count_append, List.count_cons, List.count_nil]
  omega

private lemma rearr {A' B' C' : Row n} (v : nice (row x y A B C))
    (p : (A++B++C).Perm (A'++B'++C')) : nice (row x y A' B' C') :=
  (basicPerm.trans ((p.symm.append_left [x,y]).trans basicPerm.symm)).trans v

private lemma rest {L : Row n} (v : nice (row x y L [] []))
    (w : nice (row x y A B C)) : L.Perm (A++B++C) := by
  have h : ([x,y] ++ (L ++ [] ++ [])).Perm ([x,y] ++ (A++B++C)) :=
    basicPerm.symm.trans (v.trans (w.symm.trans basicPerm))
  simpa using h

private lemma firstW (r : Rule F x y) (v : hit F (row x y A B C)) :
    win F x y A (B++C) := by
  simpa using (r.move (A:=A) (B:=[]) (C:=B) (D:=C) v)

private lemma lastW (r : Rule F x y) (v : hit F (row x y A B C)) :
    ¬ win F x y C (A++B) := by
  have u : win F x y (A++B) C :=
    r.move (C:=[]) (by simpa using v)
  exact (r.other (ULay.hit.nice u)).mp u

private lemma force (r : Rule F x y) (h : FullTurn F x y)
    (v : nice (row x y A B C))
    (l : win F x y A (B++C)) (k : ¬win F x y C (A++B)) :
    hit F (row x y A B C) := by
  rcases h _ _ _ v with w | w | w
  · exact w
  · exact (lastW r w l).elim
  · exact (k (firstW r w)).elim

private lemma dominant (r : Rule F x y) (h : FullTurn F x y)
    {L : Row n} (v : nice (row x y L [] [])) {z : Fin n}
    (hz : z ∈ L) (p : win F x y [z] (L.erase z) ↔ win F x y L [])
    (w : nice (row x y A [] C)) (s : win F x y A C ↔ win F x y L []) :
    z ∈ A := by
  by_contra nz
  have pp : L.Perm (A++C) := by simpa using rest v w
  have zc : z ∈ C := (List.mem_append.mp (pp.subset hz)).resolve_left nz
  let D := C.erase z
  have hd : C.Perm (D++[z]) :=
    (List.perm_cons_erase zc).trans (List.perm_append_comm (l₁:=[z]) (l₂:=D))
  have er : (L.erase z).Perm (A++D) := by
    apply List.Perm.cons_inv (a := z)
    apply (List.perm_cons_erase hz).symm.trans
    exact (pp.trans (hd.append_left A)).trans (by
      rw [← List.append_assoc]
      exact List.perm_append_comm)
  have ep : win F x y [] L ↔ ¬win F x y L [] :=
    r.other (rearr v (by simp))
  by_cases f : win F x y L []
  · have q : hit F (row x y A (D++[z]) []) := by
      refine force r h (rearr w ?_) ?_ ?_
      · simpa using hd.append_left A
      · simpa using r.perm (s.mpr f) (.refl _) hd
      · intro g
        exact ep.mp (r.perm g (.refl _) (pp.trans (hd.append_left A)).symm) f
    have k : win F x y (A++D) [z] := r.move (B:=D) (C:=[z]) q
    exact (r.other (ULay.hit.nice k)).mp k (r.perm (p.mpr f) (.refl _) er)
  · have q : hit F (row x y [] ([z]++D) A) := by
      refine force r h (rearr w ?_) ?_ ?_
      · simpa using (List.perm_append_comm (l₁:=A) (l₂:=C)).trans
          ((List.perm_cons_erase zc).append_right A)
      · exact r.perm (ep.mpr f) (.refl _) (pp.trans
          (List.perm_append_comm.trans ((List.perm_cons_erase zc).append_right A)))
      · intro g
        exact f (s.mp (r.perm g (.refl _) (List.perm_cons_erase zc).symm))
    have k : win F x y [z] (D++A) := r.move (B:=[z]) (C:=D) q
    exact f (p.mp (r.perm k (.refl _) (List.perm_append_comm.trans er.symm)))

private lemma closed {i j k : Fin n} (hn : 3 ≤ n)
    (hk : n.descFactorial (n-3) ≤ F.card)
    (h : ∀ w ∈ F, Starts i j k (line w)) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ a, F = cylinder a (univ \ {i,j,k}) := by
  have sorted (w) (hw : w ∈ F) := (starts_iff _ _ _ _).mp (h w hw)
  have nd : n-3 < n := Nat.sub_lt (by omega) (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.descFactorial_pos.mpr nd.le).trans_le hk)
  obtain ⟨aa,ab⟩ := sorted a ha
  have ij : i ≠ j := fun e => (ne_of_lt aa) (congrArg (pos a) e)
  have ik : i ≠ k := fun e => (ne_of_lt (aa.trans ab)) (congrArg (pos a) e)
  have jk : j ≠ k := fun e => (ne_of_lt ab) (congrArg (pos a) e)
  let Q := (univ : Pool n) \ {i,j,k}
  have core : univ \ Q = {i,j,k} := by ext t; simp [Q]
  have size : Q.card = n-3 := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [ij,ik,jk]
  refine ⟨ij,ik,jk,a, eq_of_subset_of_card_le ?_ (by rw [card_cylinder, size]; exact hk)⟩
  intro b hb
  obtain ⟨ba,bb⟩ := sorted b hb
  rw [mem_cylinder, core]
  intro s hs t ht
  simp only [mem_insert, mem_singleton] at hs ht
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> omega

private lemma rigid (hn : 3 ≤ n) (xy : x ≠ y) (r : Rule F x y) (h : FullTurn F x y)
    (hk : n.descFactorial (n-3) ≤ F.card) :
    ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ ∃ a, F = cylinder a (univ \ {x,y,z}) := by
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.descFactorial_pos.mpr (Nat.sub_le n 3)).trans_le hk)
  obtain ⟨⟨P,Q,R⟩,e⟩ := split_cuts xy r ⟨a,ha⟩
  have vv : nice (row x y P Q R) := ULay.hit.nice ⟨a,ha,e⟩
  let L := P++Q++R
  have v : nice (row x y L [] []) := rearr vv (by simp [L])
  obtain ⟨z,hz,p⟩ := pivot r h v
  by_cases f : win F x y L []
  · have core (w) (hw : w ∈ F) : Starts z x y (line w) := by
      obtain ⟨⟨A,B,C⟩,eq⟩ := split_cuts xy r ⟨w,hw⟩
      change line w = row x y A B C at eq
      have g := firstW r (A:=A) (B:=B) (C:=C) ⟨w,hw,eq⟩
      have m := dominant r h v hz p (ULay.hit.nice g) (iff_of_true g f)
      obtain ⟨I,J,e'⟩ := List.append_of_mem m
      refine ⟨I,J,B,C,?_⟩
      rw [eq,e']
      simp [row]
    obtain ⟨zx,zy,_,b,eq⟩ := closed hn hk core
    have set : ({z,x,y} : Pool n) = {x,y,z} := by ext; simp; tauto
    exact ⟨z,zx,zy,b,by rwa [← set]⟩
  · have core (w) (hw : w ∈ F) : Starts x y z (line w) := by
      obtain ⟨⟨A,B,C⟩,eq⟩ := split_cuts xy r ⟨w,hw⟩
      change line w = row x y A B C at eq
      have g : hit F (row x y A B C) := ⟨w,hw,eq⟩
      have v' : nice (row x y C [] (A++B)) :=
        rearr (ULay.hit.nice g) (by simpa using (List.perm_append_comm (l₁:=A++B) (l₂:=C)))
      have m := dominant r h v hz p v' (iff_of_false (lastW r g) f)
      obtain ⟨I,J,e'⟩ := List.append_of_mem m
      refine ⟨A,B,I,J,?_⟩
      rw [eq,e']
      simp [row]
    obtain ⟨_,xz,yz,b,eq⟩ := closed hn hk core
    exact ⟨z,xz.symm,yz.symm,b,eq⟩
end UBnd

open UBound UBnd Finset

theorem ulam_saturated_adjacency {n : ℕ} (hn : 3 ≤ n) (F : Fam n)
    (ha : Anti F (n-3)) (x y : Fin n) (xy : x ≠ y) (hs : sat F x y)
    (hk : n.descFactorial (n-3) ≤ F.card) :
    ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ ∃ a, F = cylinder a (univ \ {x,y,z}) := by
  have r := UBnd.rules hn ha hs
  exact UBnd.rigid hn xy r (UBnd.full_turn xy r hk hn) hk
