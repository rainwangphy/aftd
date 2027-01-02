import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapTotal
import AFTD.Kb.Tcs.UlamGapCap
import AFTD.Kb.Tcs.UlamSaturatedAdjacency
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_four_list_rank

Topic: combinatorics   Node: e7fd2f8dca40

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Use the marked-gap count and rigidity criterion from IN-4026. For the four-list comparison and two endpoint tests see state/campaigns/ulam_three_anticode/rank-lists.md.

For n≥3 take distinct x,y among n labels and any family F of permutations. Suppose URankPack.Fits F x y holds. This means that, for every ordered partition of the remaining labels into four lists with empty lists allowed, at most one index from 0 through 11 of the twelve orders in URankPack.trial x y belongs to F. Then twice (n+1) times the size of F plus twice the sum over F of the positions of x is at most (n+1) times n descending n−3 plus twice the sum of the positions of y.
-/

open Finset UBound ULay UStar UBnd

namespace URankPack
open scoped Classical List

structure Box (n : ℕ) where
  u : Row n
  v : Row n
  w : Row n
  z : Row n
  deriving DecidableEq

variable {n : ℕ}

def board (x y : Fin n) (b : Box n) := nice (row x y b.u (b.v ++ b.w) b.z)

lemma board_iff {x y : Fin n} {b : Box n} :
    board x y b ↔ nice (b.u ++ b.v ++ b.w ++ b.z ++ [x,y]) := by
  have e : (row x y b.u (b.v ++ b.w) b.z).Perm (b.u ++ b.v ++ b.w ++ b.z ++ [x,y]) := by
    apply List.perm_iff_count.mpr
    intro i
    simp only [row, List.count_append, List.count_cons, List.count_nil]
    omega
  exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩

private lemma box_halves {x y : Fin n} {b : Box n} :
    board x y b ↔ nice ((b.u ++ (x :: b.v)) ++ (b.w ++ (y :: b.z))) := by
  simp only [board, row, List.append_assoc, List.cons_append, List.nil_append]

private lemma box_left_pos {w : Word n} {L R : Row n} (e : line w = L ++ R) (x : Fin n) :
    x ∈ L ↔ pos w x < L.length := by
  have nd := (line_perm w).symm.nodup (List.nodup_finRange _)
  have len : pos w x < (line w).length := by simp [line,pos]
  have atp : (line w)[pos w x] = x := by simp [line,pos]
  have idx : (line w).idxOf x = pos w x := by
    simpa only [atp] using nd.idxOf_getElem _ len
  rw [← idx,e]
  by_cases h : x ∈ L
  · rw [List.idxOf_append_of_mem h]
    exact List.idxOf_lt_length_iff.symm
  rw [List.idxOf_append_of_notMem h]
  exact iff_of_false h (by omega)

private lemma box_right_pos {w : Word n} {L R : Row n} (e : line w = L ++ R) (y : Fin n) :
    y ∈ R ↔ L.length ≤ pos w y := by
  have all : y ∈ line w := (line_perm w).symm.subset (List.mem_finRange _)
  have nd := (line_perm w).symm.nodup (List.nodup_finRange _)
  rw [e] at all nd
  rw [← not_lt, ← box_left_pos e]
  exact ⟨fun h g => List.disjoint_of_nodup_append nd g h,
    fun g => (List.mem_append.mp all).resolve_left g⟩

private def box_parts (x y : Fin n) (L R : Row n) : Box n :=
  ⟨L.take (L.idxOf x), (L.drop (L.idxOf x)).tail,
    R.take (R.idxOf y), (R.drop (R.idxOf y)).tail⟩

private lemma box_parts_read {x y : Fin n} {A B C D : Row n}
    (nd : ((A ++ (x :: B)) ++ (C ++ (y :: D))).Nodup) :
    box_parts x y (A ++ (x :: B)) (C ++ (y :: D)) = ⟨A,B,C,D⟩ := by
  have na : x ∉ A := fun h =>
    List.disjoint_of_nodup_append (List.Nodup.of_append_left nd) h (by simp)
  have nc : y ∉ C := fun h =>
    List.disjoint_of_nodup_append (List.Nodup.of_append_right nd) h (by simp)
  simp only [box_parts, List.idxOf_append_of_notMem na, List.idxOf_append_of_notMem nc,
    List.idxOf_cons_self, Nat.add_zero, List.take_left, List.drop_left, List.tail_cons]

private def cut_box (x y : Fin n) (p : Σ _ : Word n, ℕ) : Box n :=
  box_parts x y ((line p.1).take p.2) ((line p.1).drop p.2)

-- The four lists retain both the word and the position of its marked gap.
private lemma cut_box_iff {x y : Fin n} {w : Word n} {k : ℕ} {b : Box n} :
    k ∈ Ioc (pos w x) (pos w y) ∧ cut_box x y ⟨w,k⟩ = b ↔
      line w = (b.u ++ (x :: b.v)) ++ (b.w ++ (y :: b.z)) ∧
      k = (b.u ++ (x :: b.v)).length := by
  have nd := (line_perm w).symm.nodup (List.nodup_finRange _)
  constructor
  · rintro ⟨sep,hb⟩
    obtain ⟨lo,hi⟩ := mem_Ioc.mp sep
    let L := (line w).take k
    let R := (line w).drop k
    have e : line w = L ++ R := (List.take_append_drop k (line w)).symm
    have len : L.length = k := by
      have hy : pos w y < (line w).length := by simp [line,pos]
      change ((line w).take k).length = k
      rw [List.length_take, min_eq_left (hi.trans hy.le)]
    have xl := (box_left_pos e x).mpr (by rw [len]; exact lo)
    have yr := (box_right_pos e y).mpr (by rw [len]; exact hi)
    obtain ⟨A,B,hL⟩ := List.append_of_mem xl
    obtain ⟨C,D,hR⟩ := List.append_of_mem yr
    rw [e,hL,hR] at nd
    change box_parts x y L R = b at hb
    rw [hL,hR,box_parts_read nd] at hb
    subst b
    rw [hL] at len
    exact ⟨by rw [e,hL,hR],len.symm⟩
  · rintro ⟨e,rfl⟩
    refine ⟨mem_Ioc.mpr ⟨(box_left_pos e x).mp (by simp), (box_right_pos e y).mp (by simp)⟩,?_⟩
    rw [e] at nd
    simp only [cut_box, e, List.take_left, List.drop_left, box_parts_read nd]

noncomputable def boxes (x y : Fin n) : Finset (Box n) :=
  ((univ : Fam n).sigma fun w => Ioc (pos w x) (pos w y)).image (cut_box x y)

lemma mem_boxes {x y : Fin n} {b : Box n} : b ∈ boxes x y ↔ board x y b := by
  unfold boxes
  constructor
  · intro h
    obtain ⟨⟨w,k⟩,hw,e⟩ := mem_image.mp h
    have eq := ((cut_box_iff (x:=x) (y:=y) (w:=w) (b:=b) (k:=k)).mp
      ⟨(mem_sigma.mp hw).2,e⟩).1
    apply box_halves.mpr
    rw [← eq]
    exact line_perm w
  · intro h
    obtain ⟨w,eq⟩ := line_surj (box_halves.mp h)
    have ks := (cut_box_iff (x:=x) (y:=y) (w:=w) (b:=b)
      (k:=(b.u ++ (x :: b.v)).length)).mpr ⟨eq,rfl⟩
    exact mem_image.mpr ⟨⟨w,(b.u ++ (x :: b.v)).length⟩,
      mem_sigma.mpr ⟨mem_univ _,ks.1⟩,ks.2⟩

lemma box_count {x y : Fin n} (hn : 3 ≤ n) (xy : x ≠ y) :
    (boxes x y).card = (n+1)*n.descFactorial (n-3) := by
  unfold boxes
  rw [card_image_of_injOn,card_sigma]
  · simp only [Nat.card_Ioc]
    exact ulam_gap_total hn xy
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb e
  obtain ⟨ea,ia⟩ := (cut_box_iff (x:=x) (y:=y) (w:=a) (k:=i)
    (b:=cut_box x y ⟨b,j⟩)).mp ⟨(mem_sigma.mp ha).2,e⟩
  obtain ⟨eb,jb⟩ := (cut_box_iff (x:=x) (y:=y) (w:=b) (k:=j)
    (b:=cut_box x y ⟨b,j⟩)).mp ⟨(mem_sigma.mp hb).2,rfl⟩
  rw [line_inj (ea.trans eb.symm),ia.trans jb.symm]

end URankPack

open Finset UBound ULay UStar UBnd

namespace URankPack
open scoped Classical List
variable {n : ℕ} {x y : Fin n} {a : Word n}
  {A B C A' B' C' : Row n}

private lemma outer_mark_pos {L R : Row n} (h : line a = L ++ x :: R) :
    pos a x = L.length := by
  have nd := (line_perm a).symm.nodup (List.nodup_finRange _)
  have len : pos a x < (line a).length := by simp [line, pos]
  have atp : (line a)[pos a x] = x := by simp [line, pos]
  have idx : (line a).idxOf x = pos a x := by
    simpa only [atp] using nd.idxOf_getElem _ len
  rw [h] at nd idx
  have out : x ∉ L := fun hx => List.disjoint_of_nodup_append nd hx (by simp)
  simpa only [List.idxOf_append_of_notMem out, List.idxOf_cons_self, Nat.add_zero] using idx.symm

private lemma outer_lengths (e : line a = row x y A B C) :
    pos a x = A.length ∧ pos a y = A.length + B.length + 1 ∧ n - pos a y = C.length + 1 := by
  have px : pos a x = A.length := outer_mark_pos (R := B ++ y :: C) (by
    simpa only [row, List.append_assoc, List.cons_append, List.nil_append] using e)
  have py : pos a y = (A ++ [x] ++ B).length := outer_mark_pos (R := C) (by
    simpa only [row, List.append_assoc, List.cons_append, List.nil_append] using e)
  have len : (line a).length = n := by simp [line]
  rw [e] at len
  simp only [row, List.length_append, List.length_cons, List.length_nil] at py len
  exact ⟨px, by omega, by omega⟩

private lemma outer_unique (e : line a = row x y A B C) (d : line a = row x y A' B' C') :
    A = A' ∧ B = B' ∧ C = C' := by
  obtain ⟨ax,ay,_⟩ := outer_lengths e
  obtain ⟨bx,by',_⟩ := outer_lengths d
  have eq := e.symm.trans d
  simp only [row, List.append_assoc, List.cons_append, List.nil_append] at eq
  obtain ⟨u,t⟩ := List.append_inj eq (ax.symm.trans bx)
  have len : B.length = B'.length := by omega
  obtain ⟨v,s⟩ := List.append_inj (List.cons.inj t).2 len
  exact ⟨u,v,(List.cons.inj s).2⟩

private lemma outer_split (h : pos a x < pos a y) :
    ∃ L M R : Row n, line a = row x y L M R := by
  have all (z : Fin n) : z ∈ line a := (line_perm _).symm.subset (List.mem_finRange _)
  obtain ⟨L,R,e⟩ := List.append_of_mem (all x)
  have hy := all y
  rw [e, List.mem_append, List.mem_cons] at hy
  rcases hy with hy | hy | hy
  · obtain ⟨P,Q,d⟩ := List.append_of_mem hy
    have bad : line a = row y x P Q R := by rw [e,d]; simp [row]
    obtain ⟨u,v,_⟩ := outer_lengths bad
    exfalso
    omega
  · exact (h.ne (congrArg (pos a) hy.symm)).elim
  · obtain ⟨P,Q,d⟩ := List.append_of_mem hy
    exact ⟨L,P,Q,by rw [e,d]; simp [row]⟩

-- Each occurrence of a word on the first face chooses a cut in its prefix.
private lemma outer_first (e : line a = row x y A B C) :
    ((boxes x y).filter fun b => line a = row x y (b.u ++ b.v) b.w b.z).card =
      A.length + 1 := by
  symm
  rw [← card_range (A.length + 1)]
  refine card_bij (fun k _ => (⟨A.take k,A.drop k,B,C⟩ : Box n)) ?_ ?_ ?_
  · intro k _
    have r : line a = row x y (A.take k ++ A.drop k) B C := by
      rw [List.take_append_drop]
      exact e
    refine mem_filter.mpr ⟨mem_boxes.mpr ?_,r⟩
    change nice (row x y (A.take k) (A.drop k ++ B) C)
    refine List.Perm.trans ?_ (line_perm a)
    rw [r]
    apply List.perm_iff_count.mpr
    intro z
    simp only [row, List.count_append]
    omega
  · intro i hi j hj eq
    have li := Nat.le_of_lt_succ (mem_range.mp hi)
    have lj := Nat.le_of_lt_succ (mem_range.mp hj)
    have d := congrArg (fun b : Box n => b.u.length) eq
    change (A.take i).length = (A.take j).length at d
    rwa [List.length_take, List.length_take, min_eq_left li, min_eq_left lj] at d
  · rintro ⟨U,V,W,Z⟩ hb
    have d : line a = row x y (U ++ V) W Z := (mem_filter.mp hb).2
    obtain ⟨u,v,w⟩ := outer_unique e d
    subst A
    subst B
    subst C
    refine ⟨U.length,mem_range.mpr ?_,?_⟩
    · rw [List.length_append]
      omega
    · simp only [List.take_left, List.drop_left]

-- On the other face the extra cut is in the suffix.
private lemma outer_last (e : line a = row x y A B C) :
    ((boxes x y).filter fun b => line a = row x y b.u b.v (b.w ++ b.z)).card =
      C.length + 1 := by
  symm
  rw [← card_range (C.length + 1)]
  refine card_bij (fun k _ => (⟨A,B,C.take k,C.drop k⟩ : Box n)) ?_ ?_ ?_
  · intro k _
    have r : line a = row x y A B (C.take k ++ C.drop k) := by
      rw [List.take_append_drop]
      exact e
    refine mem_filter.mpr ⟨mem_boxes.mpr ?_,r⟩
    change nice (row x y A (B ++ C.take k) (C.drop k))
    refine List.Perm.trans ?_ (line_perm a)
    rw [r]
    apply List.perm_iff_count.mpr
    intro z
    simp only [row, List.count_append]
    omega
  · intro i hi j hj eq
    have li := Nat.le_of_lt_succ (mem_range.mp hi)
    have lj := Nat.le_of_lt_succ (mem_range.mp hj)
    have d := congrArg (fun b : Box n => b.w.length) eq
    change (C.take i).length = (C.take j).length at d
    rwa [List.length_take, List.length_take, min_eq_left li, min_eq_left lj] at d
  · rintro ⟨U,V,W,Z⟩ hb
    have d : line a = row x y U V (W ++ Z) := (mem_filter.mp hb).2
    obtain ⟨u,v,w⟩ := outer_unique e d
    subst A
    subst B
    subst C
    refine ⟨W.length,mem_range.mpr ?_,?_⟩
    · rw [List.length_append]
      omega
    · simp only [List.take_left, List.drop_left]

private lemma outer_tally (F : Fam n) (x y : Fin n) (read : Box n → Row n) :
    ((boxes x y).filter fun b => hit F (read b)).card =
      ∑ f ∈ F, ((boxes x y).filter fun b => line f = read b).card := by
  simp only [card_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← card_filter]
  by_cases h : hit F (read b)
  · rw [if_pos h]
    obtain ⟨g,hg,e⟩ := h
    have eq : F.filter (fun f => line f = read b) = {g} := by
      ext f
      rw [mem_filter, mem_singleton]
      exact ⟨fun t => line_inj (t.2.trans e.symm), fun t => t.symm ▸ ⟨hg,e⟩⟩
    rw [eq, card_singleton]
  · rw [if_neg h]
    have eq : F.filter (fun f => line f = read b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact h ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
    rw [eq, card_empty]

lemma outer (F : Fam n) (x y : Fin n) :
    ((boxes x y).filter fun b => hit F (row x y (b.u ++ b.v) b.w b.z)).card +
      ((boxes x y).filter fun b => hit F (row x y b.u b.v (b.w ++ b.z))).card =
    ∑ f ∈ F, (if pos f x < pos f y then (pos f x + 1) + (n - pos f y) else 0) := by
  rw [outer_tally F x y (fun b => row x y (b.u ++ b.v) b.w b.z),
    outer_tally F x y (fun b => row x y b.u b.v (b.w ++ b.z)), ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : pos f x < pos f y
  · obtain ⟨L,M,R,e⟩ := outer_split h
    obtain ⟨px,_,py⟩ := outer_lengths e
    rw [if_pos h, outer_first e, outer_last e, px, py]
  · have bad (L M R : Row n) : ¬ line f = row x y L M R := by
      intro e
      obtain ⟨px,py,_⟩ := outer_lengths e
      omega
    simp [h, bad]

private lemma mid_count (e : line a = row x y A B C) :
    ((boxes x y).filter fun b => line a = row x y b.u (b.v ++ b.w) b.z).card =
      B.length + 1 := by
  symm
  rw [← card_range (B.length + 1)]
  refine card_bij (fun k _ => (⟨A,B.take k,B.drop k,C⟩ : Box n)) ?_ ?_ ?_
  · intro k _
    have r : line a = row x y A (B.take k ++ B.drop k) C := by
      rw [List.take_append_drop]
      exact e
    exact mem_filter.mpr ⟨mem_boxes.mpr (show nice (row x y A (B.take k ++ B.drop k) C) from
      r ▸ line_perm a),r⟩
  · intro i hi j hj eq
    have li := Nat.le_of_lt_succ (mem_range.mp hi)
    have lj := Nat.le_of_lt_succ (mem_range.mp hj)
    have d := congrArg (fun b : Box n => b.v.length) eq
    change (B.take i).length = (B.take j).length at d
    rwa [List.length_take, List.length_take, min_eq_left li, min_eq_left lj] at d
  · rintro ⟨U,V,W,Z⟩ hb
    have d : line a = row x y U (V ++ W) Z := (mem_filter.mp hb).2
    obtain ⟨u,v,w⟩ := outer_unique e d
    subst A
    subst B
    subst C
    refine ⟨V.length,mem_range.mpr ?_,?_⟩
    · rw [List.length_append]
      omega
    · simp only [List.take_left, List.drop_left]

lemma count_inside (F : Fam n) (x y : Fin n) :
    ((boxes x y).filter fun b => hit F (row x y b.u (b.v ++ b.w) b.z)).card =
      ∑ f ∈ F, (pos f y - pos f x) := by
  rw [outer_tally F x y (fun b => row x y b.u (b.v ++ b.w) b.z)]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : pos f x < pos f y
  · obtain ⟨L,M,R,e⟩ := outer_split h
    obtain ⟨px,py,_⟩ := outer_lengths e
    rw [mid_count e,px,py]
    omega
  · have bad (L M R : Row n) : ¬ line f = row x y L M R := by
      intro e
      obtain ⟨u,v,_⟩ := outer_lengths e
      omega
    simp [bad,Nat.sub_eq_zero_of_le (not_lt.mp h)]

end URankPack

open Finset UBound ULay UStar UBnd
namespace URankPack
open scoped Classical List
variable {n : ℕ}

def trial (x y : Fin n) (b : Box n) : ℕ → Row n
  | 0 => row x y (b.u ++ b.w) b.z.reverse b.v
  | 1 => row x y b.z b.u.reverse (b.v ++ b.w)
  | 2 => row x y b.v b.w.reverse (b.u ++ b.z)
  | 3 => row x y (b.w ++ b.z) b.v.reverse b.u
  | 4 => row y x (b.w.reverse ++ b.u.reverse) b.v b.z.reverse
  | 5 => row y x b.u.reverse (b.v ++ b.z) b.w.reverse
  | 6 => row y x b.u.reverse (b.w ++ b.z) b.v.reverse
  | 7 => row y x b.v.reverse b.u (b.z.reverse ++ b.w.reverse)
  | 8 => row y x b.z.reverse (b.u ++ b.v) b.w.reverse
  | 9 => row y x b.z.reverse (b.u ++ b.w) b.v.reverse
  | 10 => row y x (b.z.reverse ++ b.v.reverse) b.w b.u.reverse
  | _ => row y x b.w.reverse b.z (b.v.reverse ++ b.u.reverse)

def Fits (F : Fam n) (x y : Fin n) : Prop :=
  ∀ b ∈ boxes x y, ∀ i < 12, ∀ j < 12, i < j →
    hit F (trial x y b i) → hit F (trial x y b j) → False

private lemma transport {x y x' y' : Fin n} {F : Fam n} {f f' : Box n → Row n}
    (g j : Box n → Box n) (left : ∀ b, j (g b) = b) (right : ∀ b, g (j b) = b)
    (order : ∀ b : Box n, ((g b).u ++ (g b).v ++ (g b).w ++ (g b).z ++ [x',y']).Perm
        (b.u ++ b.v ++ b.w ++ b.z ++ [x,y]))
    (read : ∀ b, f' (g b) = f b) :
    ((boxes x y).filter fun b => hit F (f b)).card =
    ((boxes x' y').filter fun b => hit F (f' b)).card := by
  refine card_bij (fun b _ => g b) ?_ ?_ ?_
  · intro b hb
    obtain ⟨h,t⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_boxes.mpr (board_iff.mpr ((order b).trans
      (board_iff.mp (mem_boxes.mp h)))), (read b).symm ▸ t⟩
  · intro b _ d _ h
    exact (left b).symm.trans ((congrArg j h).trans (left d))
  intro b hb
  obtain ⟨h,t⟩ := mem_filter.mp hb
  have e := order (j b)
  rw [right] at e
  have e' := read (j b)
  rw [right] at e'
  exact ⟨j b,mem_filter.mpr ⟨mem_boxes.mpr (board_iff.mpr (e.symm.trans
    (board_iff.mp (mem_boxes.mp h)))), e' ▸ t⟩,right b⟩

set_option maxHeartbeats 2100000
lemma estimate (F : Fam n) (x y : Fin n) (fit : Fits F x y) :
    2 * (∑ w ∈ F, (if pos w x < pos w y then (pos w x+1) + (n - pos w y) else 0)) +
    2 * (∑ w ∈ F, (if pos w y < pos w x then (pos w y+1) + (n - pos w x) else 0)) +
    4 * (∑ w ∈ F, (pos w x - pos w y)) ≤ (boxes x y).card := by
  have bound : (∑ i ∈ range 12, ((boxes x y).filter fun b => hit F (trial x y b i)).card) ≤
      (boxes x y).card := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _b ∈ boxes x y, 1 := by
        apply sum_le_sum
        intro b hb
        rw [← card_filter,card_le_one]
        intro i hi j hj
        obtain ⟨i12,ti⟩ := mem_filter.mp hi
        obtain ⟨j12,tj⟩ := mem_filter.mp hj
        rcases lt_trichotomy i j with lt|eq|gt
        · exact (fit b hb i (mem_range.mp i12) j (mem_range.mp j12) lt ti tj).elim
        · exact eq
        · exact (fit b hb j (mem_range.mp j12) i (mem_range.mp i12) gt tj ti).elim
      _ = _ := by simp
  have t0 : ((boxes x y).filter fun b => hit F (trial x y b 0)).card =
      ((boxes x y).filter fun b => hit F (row x y (b.u ++ b.v) b.w b.z)).card := by
    apply transport (g:=fun b => ⟨b.u,b.w,b.z.reverse,b.v⟩) (j:=fun b => ⟨b.u,b.z,b.v,b.w.reverse⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t1 : ((boxes x y).filter fun b => hit F (trial x y b 1)).card =
      ((boxes x y).filter fun b => hit F (row x y b.u b.v (b.w ++ b.z))).card := by
    apply transport (g:=fun b => ⟨b.z,b.u.reverse,b.v,b.w⟩) (j:=fun b => ⟨b.v.reverse,b.w,b.z,b.u⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t2 : ((boxes x y).filter fun b => hit F (trial x y b 2)).card =
      ((boxes x y).filter fun b => hit F (row x y b.u b.v (b.w ++ b.z))).card := by
    apply transport (g:=fun b => ⟨b.v,b.w.reverse,b.u,b.z⟩) (j:=fun b => ⟨b.w,b.u,b.v.reverse,b.z⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t3 : ((boxes x y).filter fun b => hit F (trial x y b 3)).card =
      ((boxes x y).filter fun b => hit F (row x y (b.u ++ b.v) b.w b.z)).card := by
    apply transport (g:=fun b => ⟨b.w,b.z,b.v.reverse,b.u⟩) (j:=fun b => ⟨b.z,b.w.reverse,b.u,b.v⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t4 : ((boxes x y).filter fun b => hit F (trial x y b 4)).card =
      ((boxes y x).filter fun b => hit F (row y x (b.u ++ b.v) b.w b.z)).card := by
    apply transport (g:=fun b => ⟨b.w.reverse,b.u.reverse,b.v,b.z.reverse⟩) (j:=fun b => ⟨b.v.reverse,b.w,b.u.reverse,b.z.reverse⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t5 : ((boxes x y).filter fun b => hit F (trial x y b 5)).card =
      ((boxes y x).filter fun b => hit F (row y x b.u (b.v ++ b.w) b.z)).card := by
    apply transport (g:=fun b => ⟨b.u.reverse,b.v,b.z,b.w.reverse⟩) (j:=fun b => ⟨b.u.reverse,b.v,b.z.reverse,b.w⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t6 : ((boxes x y).filter fun b => hit F (trial x y b 6)).card =
      ((boxes y x).filter fun b => hit F (row y x b.u (b.v ++ b.w) b.z)).card := by
    apply transport (g:=fun b => ⟨b.u.reverse,b.w,b.z,b.v.reverse⟩) (j:=fun b => ⟨b.u.reverse,b.z.reverse,b.v,b.w⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t7 : ((boxes x y).filter fun b => hit F (trial x y b 7)).card =
      ((boxes y x).filter fun b => hit F (row y x b.u b.v (b.w ++ b.z))).card := by
    apply transport (g:=fun b => ⟨b.v.reverse,b.u,b.z.reverse,b.w.reverse⟩) (j:=fun b => ⟨b.v,b.u.reverse,b.z.reverse,b.w.reverse⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t8 : ((boxes x y).filter fun b => hit F (trial x y b 8)).card =
      ((boxes y x).filter fun b => hit F (row y x b.u (b.v ++ b.w) b.z)).card := by
    apply transport (g:=fun b => ⟨b.z.reverse,b.u,b.v,b.w.reverse⟩) (j:=fun b => ⟨b.v,b.w,b.z.reverse,b.u.reverse⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t9 : ((boxes x y).filter fun b => hit F (trial x y b 9)).card =
      ((boxes y x).filter fun b => hit F (row y x b.u (b.v ++ b.w) b.z)).card := by
    apply transport (g:=fun b => ⟨b.z.reverse,b.u,b.w,b.v.reverse⟩) (j:=fun b => ⟨b.v,b.z.reverse,b.w,b.u.reverse⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t10 : ((boxes x y).filter fun b => hit F (trial x y b 10)).card =
      ((boxes y x).filter fun b => hit F (row y x (b.u ++ b.v) b.w b.z)).card := by
    apply transport (g:=fun b => ⟨b.z.reverse,b.v.reverse,b.w,b.u.reverse⟩) (j:=fun b => ⟨b.z.reverse,b.v.reverse,b.w,b.u.reverse⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  have t11 : ((boxes x y).filter fun b => hit F (trial x y b 11)).card =
      ((boxes y x).filter fun b => hit F (row y x b.u b.v (b.w ++ b.z))).card := by
    apply transport (g:=fun b => ⟨b.w.reverse,b.z,b.v.reverse,b.u.reverse⟩) (j:=fun b => ⟨b.z.reverse,b.w.reverse,b.u.reverse,b.v⟩)
    · rintro ⟨u,v,w,z⟩; simp
    · rintro ⟨u,v,w,z⟩; simp
    · intro b
      apply List.perm_iff_count.mpr
      intro a
      simp only [List.count_reverse,List.count_append,List.count_cons,List.count_nil]
      omega
    · intro b
      rfl
  rw [← outer,← outer,← count_inside]
  simp only [show 12 = Nat.succ 11 by rfl, sum_range_succ, sum_range_zero] at bound
  rw [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11] at bound
  omega

end URankPack
open URankPack

theorem ulam_four_list_rank {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (xy : x ≠ y)
    (F : Fam n) (fit : Fits F x y) :
    2 * (n+1) * F.card + 2 * (∑ w ∈ F, pos w x) ≤
      (n+1)*n.descFactorial (n-3) + 2 * (∑ w ∈ F, pos w y) := by
  classical
  have h := estimate F x y fit
  rw [box_count hn xy, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib] at h
  have eq : (∑ w ∈ F, (2*(n+1) + 2 * pos w x)) ≤
      (n+1)*n.descFactorial (n-3) + ∑ w ∈ F, 2*pos w y := by
    apply le_trans _ (Nat.add_le_add_right h _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have ex : pos w x ≠ pos w y := fun e => xy (w.symm.injective (Fin.ext e))
    have hx : pos w x < n := (w.symm x).isLt
    have hy : pos w y < n := (w.symm y).isLt
    split_ifs <;> omega
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
    Nat.mul_comm F.card] using eq
