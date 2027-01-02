import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapRigidity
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
# ulam_gap_classification

Topic: combinatorics   Node: 3f9d527aed16

Provenance: original. Related work: OP-4544, IN-4026. For the common-length-three case of Conjecture 1 of arXiv:2403.02276 and the question in arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/strip-search.md and gap-cuts.md.

Let n be an implicit natural number with 3 ≤ n, and x,y distinct implicit elements of Fin n. Take F of type UBound.Fam n and assume UBound.Anti F (n-3), the existing anticode predicate requiring that for all a,b in F the longest common subsequence length is at least n-(n-3), namely three. Then twice the sum over w in F of (UBound.pos w y - UBound.pos w x) with truncated natural subtraction equals (n+1)*n.descFactorial (n-3) if and only if UGapLaw F x y holds. The rule says that for all lists A,B,C such that A x B y C is a permutation, this word belongs to F exactly when for every word D x E y G belonging to F the lists B and E have a label in common.
-/

open UBound UStar ULay UBnd Finset
open scoped List Classical

def UGapLaw {n : ℕ} (F : Fam n) (x y : Fin n) : Prop :=
  ∀ A B C : Row n, nice (row x y A B C) →
    (hit F (row x y A B C) ↔
      ∀ D E G : Row n, hit F (row x y D E G) → ∃ z ∈ B, z ∈ E)

namespace UGapLaw
variable {n : ℕ} {F : Fam n} {x y : Fin n} {L R : Row n} {w : Word n}

-- The cut representation from ulam_gap_cap, for the converse bound.
-- A cut after k letters separates x from y just when pos x < k ≤ pos y.
private lemma left_iff (e : line w = L ++ R) (x : Fin n) :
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

private lemma right_iff (e : line w = L ++ R) (y : Fin n) :
    y ∈ R ↔ L.length ≤ pos w y := by
  have all : y ∈ line w := (line_perm w).symm.subset (List.mem_finRange _)
  have nd := (line_perm w).symm.nodup (List.nodup_finRange _)
  rw [e] at all nd
  rw [← not_lt, ← left_iff e]
  exact ⟨fun h g => List.disjoint_of_nodup_append nd g h,
    fun g => (List.mem_append.mp all).resolve_left g⟩

private def splitAtGap (p : Σ _ : Word n, ℕ) : Row n × Row n :=
  ((line p.1).take p.2, (line p.1).drop p.2)

private def cuts (F : Fam n) (x y : Fin n) : Finset (Row n × Row n) :=
  (F.sigma (fun w => Ioc (pos w x) (pos w y))).image splitAtGap

private lemma prefix_len (w : Word n) {k : ℕ} (h : k ≤ pos w y) :
    ((line w).take k).length = k := by
  have p : pos w y < (line w).length := by simp [line,pos]
  rw [List.length_take,min_eq_left (h.trans p.le)]

private lemma card_cuts (F : Fam n) (x y : Fin n) :
    (cuts F x y).card = ∑ w ∈ F, (pos w y - pos w x) := by
  unfold cuts
  rw [card_image_of_injOn,card_sigma]
  · simp only [Nat.card_Ioc]
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb e
  have hi : i ≤ pos a y := (mem_Ioc.mp (mem_sigma.mp ha).2).2
  have hj : j ≤ pos b y := (mem_Ioc.mp (mem_sigma.mp hb).2).2
  have ij := congrArg (fun p : Row n × Row n => p.1.length) e
  simp only [splitAtGap, prefix_len a hi, prefix_len b hj] at ij
  have ab := congrArg (fun p : Row n × Row n => p.1 ++ p.2) e
  simp only [splitAtGap,List.take_append_drop] at ab
  rw [line_inj ab,ij]

private lemma mem_cuts : (L,R) ∈ cuts F x y ↔ hit F (L ++ R) ∧ x ∈ L ∧ y ∈ R := by
  constructor
  · rintro h
    obtain ⟨⟨w,k⟩,hw,e⟩ := mem_image.mp h
    obtain ⟨wf,sep⟩ := mem_sigma.mp hw
    have l : pos w x < k := (mem_Ioc.mp sep).1
    have r : k ≤ pos w y := (mem_Ioc.mp sep).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have wr := (List.take_append_drop k (line w)).symm
    refine ⟨⟨w,wf,wr⟩,(left_iff wr x).mpr ?_,(right_iff wr y).mpr ?_⟩
    · rwa [prefix_len w r]
    · rwa [prefix_len w r]
  rintro ⟨⟨w,wf,e⟩,xl,yr⟩
  refine mem_image.mpr ⟨⟨w,L.length⟩,mem_sigma.mpr ⟨wf,mem_Ioc.mpr
    ⟨(left_iff e x).mp xl,(right_iff e y).mp yr⟩⟩,?_⟩
  simp only [splitAtGap,e,List.take_left,List.drop_left]

private def turn (p : Row n × Row n) : Row n × Row n := (p.1.reverse,p.2.reverse)


private lemma count_full (full : UGapFull F x y) :
    (∑ w : Word n, (pos w y - pos w x)) ≤ 2 * ∑ w ∈ F, (pos w y - pos w x) := by
  have sub : cuts univ x y ⊆ cuts F x y ∪ (cuts F x y).image turn := by
    rintro ⟨L,R⟩ hp
    obtain ⟨h,hx,hy⟩ := mem_cuts.mp hp
    obtain ⟨A,B,e⟩ := List.append_of_mem hx
    obtain ⟨C,D,d⟩ := List.append_of_mem hy
    have v : nice (row x y A (B ++ C) D) := by
      simpa only [e,d,row,List.append_assoc,List.cons_append,List.nil_append] using h.nice
    rcases full A B C D v with a|a
    · apply mem_union_left
      refine mem_cuts.mpr ⟨?_,hx,hy⟩
      simpa [e,d,row] using a
    · apply mem_union_right
      refine mem_image.mpr ⟨(L.reverse,R.reverse),mem_cuts.mpr ⟨?_, by simpa, by simpa⟩,
        by simp [turn]⟩
      simpa [e,d,row] using a
  rw [← card_cuts,← card_cuts,two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private lemma mid_iff {A B C : Row n} (e : line w = row x y A B C) {z : Fin n} :
    z ∈ B ↔ pos w x < pos w z ∧ pos w z < pos w y := by
  constructor
  · intro h
    obtain ⟨P,Q,d⟩ := List.append_of_mem h
    exact (starts_iff _ _ _ _).mp ⟨A,P,Q,C,by simp [e,row,d]⟩
  rintro ⟨a,b⟩
  have all : z ∈ line w := (line_perm w).symm.subset (List.mem_finRange _)
  have before : (line w).Pairwise (fun x y => pos w x < pos w y) := by
    rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
    intro i j h
    simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp h)
  rw [e] at all before
  simp only [row,List.append_assoc,List.cons_append,List.nil_append] at all before
  have p := List.pairwise_append.mp before
  have q := List.pairwise_cons.mp p.2.1
  have r := List.pairwise_append.mp q.2
  have u := List.pairwise_cons.mp r.2.1
  rcases List.mem_append.mp all with h | h
  · exact (not_lt_of_ge a.le (p.2.2 z h x (by simp))).elim
  rcases List.mem_cons.mp h with h | h
  · subst z; omega
  rcases List.mem_append.mp h with h | h
  · exact h
  rcases List.mem_cons.mp h with h | h
  · subst z; omega
  exact (not_lt_of_ge b.le (u.1 z h)).elim

private lemma no_overlap {A B C : Row n} (v : nice (row x y A B C)) {i : Fin n}
    (h : i ∈ B) : i ∉ A.reverse ++ C.reverse := by
  have nd := v.symm.nodup (List.nodup_finRange _)
  simp only [row,List.append_assoc,List.cons_append,List.nil_append] at nd
  simp only [List.mem_append,List.mem_reverse]
  rintro (a|c)
  · exact List.disjoint_of_nodup_append nd a (by simp [h])
  have e := (List.nodup_cons.mp nd.of_append_right).2
  exact List.disjoint_of_nodup_append e h (by simp [c])

private lemma rest {A B C D E G : Row n} (v : nice (row x y A B C))
    (w : nice (row x y D E G)) {i : Fin n} (h : i ∈ E) (g : i ∉ B) :
    i ∈ A.reverse ++ C.reverse := by
  have all : i ∈ row x y A B C := v.symm.subset (List.mem_finRange i)
  have nd := w.symm.nodup (List.nodup_finRange _)
  simp only [row,List.append_assoc,List.cons_append,List.nil_append] at nd
  have u := List.nodup_cons.mp nd.of_append_right
  have ix : i ≠ x := by
    rintro rfl
    exact u.1 (by simp [h])
  have iy : i ≠ y := by
    rintro rfl
    exact List.disjoint_of_nodup_append u.2 h (by simp)
  simpa [row,ix,iy,g] using all

private lemma alt {A B C D : Row n} (x y : Fin n) (v : nice (row x y A (B ++ C) D)) :
    nice (row x y B.reverse (A.reverse ++ D.reverse) C.reverse) := by
  refine List.Perm.trans ?_ v
  rw [List.perm_iff_count]
  intro i
  simp only [row,List.count_append,List.count_reverse]
  omega

private lemma cover (law : UGapLaw F x y) : UGapFull F x y := by
  intro A B C D v
  by_cases h : hit F (row x y A (B ++ C) D)
  · exact .inl h
  rw [law _ _ _ v] at h
  push Not at h
  obtain ⟨P,Q,R,w,dis⟩ := h
  right
  rw [law _ _ _ (alt x y v)]
  intro L M N t
  obtain ⟨i,iq,im⟩ := (law _ _ _ w.nice).mp w L M N t
  have ic : i ∉ B ++ C := fun g => dis i g iq
  exact ⟨i,rest v w.nice iq ic,im⟩

private lemma criteria (full : UGapFull F x y)
    (shares : ∀ a ∈ F, ∀ b ∈ F, ∃ z, (pos a x < pos a z ∧ pos a z < pos a y) ∧
      (pos b x < pos b z ∧ pos b z < pos b y)) : UGapLaw F x y := by
  intro A B C v
  constructor
  · rintro ⟨a,af,e⟩ D E G ⟨b,bf,d⟩
    obtain ⟨z,p,q⟩ := shares a af b bf
    exact ⟨z,(mid_iff e).mpr p,(mid_iff d).mpr q⟩
  intro h
  rcases full A [] B C v with w|w
  · exact w
  obtain ⟨z,p,q⟩ := h _ _ _ w
  exact (no_overlap v p q).elim
end UGapLaw

theorem ulam_gap_classification {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (xy : x ≠ y)
    (F : Fam n) (ha : Anti F (n-3)) :
    2 * (∑ w ∈ F, (pos w y - pos w x)) = (n+1)*n.descFactorial (n-3) ↔ UGapLaw F x y := by
  have cap := ulam_gap_cap (x:=x) (y:=y) hn F ha
  rw [ulam_gap_total hn xy] at cap
  constructor
  · intro e
    exact UGapLaw.criteria (cap.2 e.ge) (ulam_gap_rigidity hn xy F ha e.ge).1
  intro law
  have count := UGapLaw.count_full (UGapLaw.cover law)
  rw [ulam_gap_total hn xy] at count
  exact le_antisymm cap.1 count
