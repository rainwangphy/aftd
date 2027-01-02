import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSaturatedAdjacency
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_gap_cap

Topic: combinatorics   Node: e0ebe542f31b

Provenance: helper lemma. OP-4544, IN-4026. For the common-length-three case of Conjecture 1 of arXiv:2403.02276 and the question in arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/strip-search.md and gap-cuts.md.

Let n be at least three and F a family of permutations of n labels in which any pair shares an ordered triple. For two labels x,y the sum of the positive forward distances from x to y over F is at most half the same sum over every word. Equality implies that for every cut separating x on the left from y on the right, either the word or the word with each side individually reversed belongs to F.
-/

open UBound UStar ULay UBnd Finset

def UGapFull {n : ℕ} (F : Fam n) (x y : Fin n) : Prop :=
  ∀ A B C D : Row n, nice (row x y A (B ++ C) D) →
    hit F (row x y A (B ++ C) D) ∨
    hit F (row x y B.reverse (A.reverse ++ D.reverse) C.reverse)

namespace UGapCap
variable {n : ℕ} {x y : Fin n} {F : Fam n} {L R : Row n} {w : Word n}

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

private lemma turn_turn (p : Row n × Row n) : turn (turn p) = p := by
  simp [turn]

private lemma ambient (p : Row n × Row n) (h : p ∈ cuts F x y) :
    p ∈ cuts univ x y ∧ turn p ∈ cuts univ x y := by
  obtain ⟨L,R⟩ := p
  obtain ⟨⟨w,_,e⟩,xl,yr⟩ := mem_cuts.mp h
  refine ⟨mem_cuts.mpr ⟨⟨w,mem_univ _,e⟩,xl,yr⟩,
    mem_cuts.mpr ⟨?_,List.mem_reverse.mpr xl,List.mem_reverse.mpr yr⟩⟩
  have perm : nice (L ++ R) := by rw [← e]; exact line_perm w
  obtain ⟨a,ha⟩ := line_surj (((List.reverse_perm L).append (List.reverse_perm R)).trans perm)
  exact ⟨a,mem_univ _,ha⟩

private lemma separate (hn : 3 ≤ n) (ha : Anti F (n-3)) (x y : Fin n) :
    Disjoint (cuts F x y) ((cuts F x y).image turn) := by
  apply disjoint_left.mpr
  intro p h k
  obtain ⟨⟨L,R⟩,s,rfl⟩ := mem_image.mp k
  exact ULay.exclude hn ha (mem_cuts.mp s).1 (mem_cuts.mp h).1
    ⟨L,R,List.sublist_append_left _ _,List.sublist_append_right _ _,
      List.sublist_append_left _ _,List.sublist_append_right _ _,
      fun _ hi => List.mem_append.mp hi⟩

end UGapCap

open UGapCap

theorem ulam_gap_cap {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (F : Fam n)
    (ha : Anti F (n-3)) :
    2 * (∑ w ∈ F, (pos w y - pos w x)) ≤ (∑ w : Word n, (pos w y - pos w x)) ∧
    ((∑ w : Word n, (pos w y - pos w x)) ≤ 2 * (∑ w ∈ F, (pos w y - pos w x)) →
      UGapFull F x y) := by
  let K := cuts F x y ∪ (cuts F x y).image turn
  have sub : K ⊆ cuts univ x y := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (ambient p h).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (ambient q hq).2
  have eq : K.card = 2 * (∑ w ∈ F, (pos w y - pos w x)) := by
    unfold K
    rw [card_union_of_disjoint (separate hn ha x y),
      card_image_of_injective _ (Function.Involutive.injective turn_turn), card_cuts, two_mul]
  rw [← eq,← card_cuts]
  refine ⟨card_le_card sub,?_⟩
  intro full A B C D perm
  let L := A ++ [x] ++ B
  let R := C ++ [y] ++ D
  have v : nice (L ++ R) := by simpa only [L,R,row,List.append_assoc] using perm
  obtain ⟨w,hw⟩ := line_surj v
  have p : (L,R) ∈ cuts univ x y :=
    mem_cuts.mpr ⟨⟨w,mem_univ _,hw⟩,by simp [L],by simp [R]⟩
  rw [← eq_of_subset_of_card_le sub full] at p
  rcases mem_union.mp p with h | h
  · left
    simpa only [L,R,row,List.append_assoc] using (mem_cuts.mp h).1
  right
  obtain ⟨q,hq,e⟩ := mem_image.mp h
  have p' : (L.reverse,R.reverse) ∈ cuts F x y := by
    change turn (L,R) ∈ _
    rwa [← e,turn_turn]
  simpa [L,R,row,List.append_assoc] using (mem_cuts.mp p').1
