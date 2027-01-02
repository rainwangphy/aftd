import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapCap
import AFTD.Kb.Tcs.UlamGapTotal
import AFTD.Kb.Tcs.UlamOrderedBlocks
import AFTD.Kb.Tcs.UlamOrderedBlockEquality
import AFTD.Kb.Tcs.UlamSaturatedAdjacency
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict

/-!
# ulam_gap_rigidity

Topic: combinatorics   Node: 7518d2140ad0

Provenance: original. Related work: OP-4544, IN-4026. For the common-length-three case of Conjecture 1 of arXiv:2403.02276 and the question in arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/strip-search.md and gap-cuts.md.

For n at least three let F be a family of permutations on n labels in which every two share an ordered triple. Suppose that for two distinct fixed labels x,y the sum over F of the positive part of the position of y minus that of x is at least (n+1)n!/12. Then every two members have a common ordered triple starting at x and ending at y, with the middle label allowed to depend on the pair. In particular the family has size at most n!/6 and equality forces a cylinder on three labels.
-/

open UBound UStar ULay UBnd Finset
open scoped List Classical

set_option maxHeartbeats 800000
namespace URankEdge
variable {n : ℕ} {F : Fam n} {x y : Fin n} {A B C D E G L T : Row n}

private lemma outer_flip (x y : Fin n) (B : Row n) (a : A <+ L) (c : C <+ L) :
    Flip (row x y A B C) (row x y [] L.reverse B.reverse) := by
  refine ⟨A ++ [x], B ++ [y] ++ C, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [row, List.append_assoc] using List.sublist_append_left (A ++ [x]) (B ++ [y] ++ C)
  · simpa only [row, List.append_assoc] using List.sublist_append_right (A ++ [x]) (B ++ [y] ++ C)
  · simpa only [row, List.reverse_append, List.reverse_singleton, List.nil_append,
        List.append_assoc, List.append_nil] using
      ((a.reverse.append_left [x]).trans (List.sublist_append_left _ ([y] ++ B.reverse)))
  · simpa only [row, List.reverse_append, List.reverse_singleton, List.nil_append,
        List.append_assoc] using
      ((c.reverse.append_right ([y] ++ B.reverse)).trans (List.sublist_append_right [x] _))
  · intro i hi
    simp only [row, List.mem_append] at hi ⊢
    tauto

private lemma reshuffle (hn : 3 ≤ n) (ha : Anti F (n-3)) (full : UGapFull F x y)
    (h : hit F (row x y A B C)) (p : (A ++ C).Perm (E ++ D))
    (a : A <+ E ++ D) (c : C <+ E ++ D) : hit F (row x y D B E) := by
  have v : nice (row x y D B E) := by
    refine List.Perm.trans ?_ h.nice
    rw [List.perm_iff_count] at p ⊢
    intro i
    specialize p i
    simp only [row, List.count_append] at p ⊢
    omega
  rcases full D [] B E v with w | w
  · exact w
  apply (exclude hn ha h w _).elim
  simpa only [List.reverse_append, List.reverse_nil] using outer_flip x y B a c

private lemma outer_perm (hn : 3 ≤ n) (ha : Anti F (n-3)) (full : UGapFull F x y)
    (p : A.Perm C) (P : Row n) (w : hit F (row x y (P ++ A) B [])) :
    hit F (row x y (P ++ C) B []) := by
  induction p generalizing P with
  | nil => exact w
  | cons z _ ih =>
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      ih (P ++ [z]) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using w)
  | trans _ _ a b => exact b P (a P w)
  | swap u v R =>
    have mid : hit F (row x y (u :: R) B (P ++ [v])) := by
      refine reshuffle hn ha full w ?_ ?_ (List.nil_sublist _)
      · simp
      · simp
    refine reshuffle hn ha full mid ?_ ?_ ?_
    · simp only [List.nil_append]
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
    · exact (List.Sublist.cons_cons u (List.sublist_cons_self v R)).trans
        (List.sublist_append_right P _)
    · exact (List.sublist_cons_of_sublist u (List.sublist_append_left [v] R)).append_left P

private lemma outside (hn : 3 ≤ n) (ha : Anti F (n-3)) (full : UGapFull F x y)
    (h : hit F (row x y A B C)) (p : (A ++ C).Perm (E ++ D)) :
    hit F (row x y D B E) := by
  have w : hit F (row x y (A ++ C) B []) :=
    reshuffle hn ha full h (.refl _) (List.sublist_append_left _ _) (List.sublist_append_right _ _)
  have w' := outer_perm hn ha full p [] w
  exact reshuffle hn ha full (show hit F (row x y (E ++ D) B []) from w')
    (by simp) (.refl _) (List.nil_sublist _)

private lemma clash (x y : Fin n) (T B E : Row n) :
    Flip (row x y T B E.reverse) (row x y B.reverse E T.reverse) := by
  refine ⟨T ++ [x] ++ B, [y] ++ E.reverse, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [row, List.append_assoc] using
      List.sublist_append_left (T ++ [x] ++ B) ([y] ++ E.reverse)
  · simpa only [row, List.append_assoc] using
      List.sublist_append_right (T ++ [x] ++ B) ([y] ++ E.reverse)
  · simpa only [row, List.reverse_append, List.reverse_singleton, List.append_assoc]
      using (List.sublist_append_right (E ++ [y]) T.reverse).append_left (B.reverse ++ [x])
  · simpa only [row, List.reverse_append, List.reverse_reverse, List.reverse_singleton,
      List.append_assoc] using
        ((List.sublist_append_left (E ++ [y]) T.reverse).trans
          (List.sublist_append_right (B.reverse ++ [x]) _))
  · intro i hi
    simp only [row, List.mem_append] at hi ⊢
    tauto

private lemma meet (hn : 3 ≤ n) (ha : Anti F (n-3)) (full : UGapFull F x y)
    (h : hit F (row x y A B C)) (g : hit F (row x y D E G)) : ∃ z ∈ B, z ∈ E := by
  by_contra! dis
  have base : (row x y A B C).Perm (row x y D E G) := h.nice.trans g.nice.symm
  have eq (i : Fin n) : (A ++ C).count i + B.count i = (D ++ G).count i + E.count i := by
    have k := List.perm_iff_count.mp base i
    simp only [row,List.count_append] at k ⊢
    omega
  have sub : E ⊆ A ++ C := by
    intro i ie
    have q := eq i
    have zero := List.count_eq_zero_of_not_mem (show i ∉ B from fun t => dis i t ie)
    have pos := List.count_pos_iff.mpr ie
    exact List.count_pos_iff.mp (by omega)
  have nd := g.nice.symm.nodup (List.nodup_finRange _)
  have ne : E.Nodup := (nd.of_append_left.of_append_left).of_append_right
  let p := fun i => decide (i ∈ E)
  let T := (A ++ C).filter (fun i => !p i)
  have ad := List.filter_append_perm p (A ++ C)
  have pe : ((A ++ C).filter p).Perm E := by
    have nc : (A ++ C).Nodup := by
      have pa : (row x y A B C).Perm ((A ++ C) ++ ([x,y] ++ B)) := by
        rw [List.perm_iff_count]
        intro i
        simp only [row,List.count_append,List.count_cons,List.count_nil]
        omega
      exact (pa.nodup (h.nice.symm.nodup (List.nodup_finRange _))).of_append_left
    rw [List.perm_ext_iff_of_nodup (nc.filter _) ne]
    intro i
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact ⟨fun t => t.2,fun t => ⟨sub t,t⟩⟩
  have pc : (A ++ C).Perm (E.reverse ++ T) :=
    ad.symm.trans ((pe.trans (List.reverse_perm _).symm).append_right _)
  have pd : (D ++ G).Perm (T.reverse ++ B.reverse) := by
    rw [List.perm_iff_count]
    intro i
    have k := List.perm_iff_count.mp pc i
    have q := eq i
    simp only [List.count_append,List.count_reverse] at q k ⊢
    omega
  exact exclude hn ha (outside hn ha full h pc) (outside hn ha full g pd) (clash _ _ _ _ _)

private lemma whole (hn : 3 ≤ n) (ha : Anti F (n-3)) (full : UGapFull F x y)
    (v : nice (row x y [] L [])) : hit F (row x y [] L []) := by
  rcases full [] [] L [] v with w | w
  · exact w
  obtain ⟨z,h,_⟩ := meet hn ha full w w
  simp at h

private lemma forbid (hn : 3 ≤ n) (ha : Anti F (n-3)) (full : UGapFull F x y)
    (h : hit F (row y x A B C)) : False := by
  let U := B.reverse ++ A.reverse ++ C.reverse
  have v : nice (row x y [] U []) := by
    refine List.Perm.trans ?_ h.nice
    rw [List.perm_iff_count]
    intro i
    simp only [U, row, List.count_append, List.count_reverse, List.count_nil]
    omega
  apply exclude hn ha h (whole hn ha full v)
  refine ⟨A ++ B ++ [x], [y] ++ C, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [row,List.append_assoc] using
      ((List.sublist_append_right [y] B).append_left A |>.append_right [x] |>.trans
        (List.sublist_append_left _ C))
  · simpa only [row,List.append_assoc] using
      ((List.sublist_append_right (B ++ [x]) C).append_left [y] |>.trans
        (List.sublist_append_right A _))
  · simpa only [row,U,List.reverse_append,List.reverse_singleton,List.nil_append,
      List.append_nil,List.append_assoc] using
      (List.sublist_append_left ([x] ++ B.reverse ++ A.reverse) (C.reverse ++ [y]))
  · simpa only [row,U,List.reverse_append,List.reverse_singleton,List.nil_append,
      List.append_nil,List.append_assoc] using
      (List.sublist_append_right ([x] ++ B.reverse ++ A.reverse) (C.reverse ++ [y]))
  · intro i hi
    simp only [row,List.mem_append] at hi ⊢
    tauto


private lemma decomp (hn : 3 ≤ n) (xy : x ≠ y) (ha : Anti F (n-3)) (full : UGapFull F x y)
    {w : Word n} (h : w ∈ F) : ∃ A B C, line w = row x y A B C := by
  have mem (z : Fin n) : z ∈ line w := (line_perm w).symm.subset (List.mem_finRange _)
  obtain ⟨L,R,e⟩ := List.append_of_mem (mem x)
  have ey := mem y
  rw [e,List.mem_append,List.mem_cons] at ey
  rcases ey with yl | eq | yr
  · obtain ⟨A,B,d⟩ := List.append_of_mem yl
    have p : hit F (row y x A B R) := by
      refine ⟨w,h,?_⟩
      simp [e,d,row]
    exact (forbid hn ha full p).elim
  · exact (xy eq.symm).elim
  obtain ⟨B,C,d⟩ := List.append_of_mem yr
  exact ⟨L,B,C,by simp [e,d,row]⟩

private lemma shares (hn : 3 ≤ n) (xy : x ≠ y) (ha : Anti F (n-3)) (full : UGapFull F x y)
    {a b : Word n} (af : a ∈ F) (bf : b ∈ F) :
    ∃ z, (pos a x < pos a z ∧ pos a z < pos a y) ∧ (pos b x < pos b z ∧ pos b z < pos b y) := by
  obtain ⟨A,B,C,e⟩ := decomp hn xy ha full af
  obtain ⟨D,E,G,d⟩ := decomp hn xy ha full bf
  obtain ⟨z,u,v⟩ := meet (A:=A) (B:=B) (C:=C) (D:=D) (E:=E) (G:=G)
    hn ha full ⟨a,af,e⟩ ⟨b,bf,d⟩
  obtain ⟨P,Q,be⟩ := List.append_of_mem u
  obtain ⟨R,S,ee⟩ := List.append_of_mem v
  refine ⟨z, (starts_iff _ _ _ _).mp ⟨A,P,Q,C,?_⟩, (starts_iff _ _ _ _).mp ⟨D,R,S,G,?_⟩⟩
  · simp [e,row,be]
  · simp [d,row,ee]

end URankEdge

open URankEdge

theorem ulam_gap_rigidity {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (xy : x ≠ y)
    (F : Fam n) (ha : Anti F (n-3))
    (high : (n+1)*n.descFactorial (n-3) ≤ 2 * (∑ w ∈ F, (pos w y - pos w x))) :
    (∀ a ∈ F, ∀ b ∈ F, ∃ z, (pos a x < pos a z ∧ pos a z < pos a y) ∧
      (pos b x < pos b z ∧ pos b z < pos b y)) ∧
    F.card ≤ n.descFactorial (n-3) ∧ (n.descFactorial (n-3) ≤ F.card →
      ∃ (Q : Pool n) (z : Word n), Q.card = n-3 ∧ F = cylinder z Q) := by
  classical
  rw [← ulam_gap_total hn xy] at high
  have full := (ulam_gap_cap hn F ha).2 high
  refine ⟨fun _ af _ bf => shares hn xy ha full af bf, ?_⟩
  let mid (w : Word n) := univ.filter fun z => pos w x < pos w z ∧ pos w z < pos w y
  let B (w : Word n) (i : Fin (n-(n-3))) : Pool n :=
    if i.val = 0 then {x} else if i.val = 1 then mid w else {y}
  have ok : ∀ a ∈ F, ∀ i j, i < j → ∀ u ∈ B a i, ∀ v ∈ B a j, pos a u < pos a v := by
    intro a af i j ij u ui v vj
    obtain ⟨z,⟨xz,zy⟩,_⟩ := shares hn xy ha full af af
    have q : pos a x < pos a y := xz.trans zy
    have p : i.val < j.val := ij
    simp only [B,mid] at ui vj
    split_ifs at ui vj <;> simp only [mem_singleton,mem_filter,mem_univ,true_and] at ui vj <;>
      subst_vars <;> omega
  have inter : ∀ a ∈ F, ∀ b ∈ F, ∀ i, ∃ u ∈ B a i, u ∈ B b i := by
    intro a af b bf i
    obtain ⟨z,p,q⟩ := shares hn xy ha full af bf
    unfold B
    split_ifs
    · exact ⟨x,mem_singleton_self _,mem_singleton_self _⟩
    · exact ⟨z,mem_filter.mpr ⟨mem_univ _,p⟩,mem_filter.mpr ⟨mem_univ _,q⟩⟩
    · exact ⟨y,mem_singleton_self _,mem_singleton_self _⟩
  have up := ulam_ordered_blocks (d:=n-3) (by omega) F B ok inter
  refine ⟨up,fun low => ?_⟩
  obtain ⟨A,z,sz,inF⟩ := ulam_ordered_block_equality (d:=n-3) (by omega) F B ok inter
    (le_antisymm up low)
  refine ⟨univ \ A,z,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  ext a
  rw [inF,mem_cylinder,show univ \ (univ \ A) = A by ext; simp]
  rfl
