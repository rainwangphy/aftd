import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteBalancedBlockUniqueExit

/-!
# not_bipartite_three_twin_separation

Topic: graphs   Node: f8bf73889bce

Provenance: helper lemma. IN-3425, experiment 93123. Obstruction to grouping three rows in the separation argument for OP-3897, arXiv:2612.27174 section 6. See the cycle separation note for session 5.

Use the given list of twenty-four directed arcs between six rows 0 through 5 and six columns 6 through 11. The orientations in successive rows are --+-++, ++--+-, +-++--, -+...., ..-+.., ....-+, with + directed from row to column, - in reverse, and dots missing. There are no parallel or opposite arcs, all arcs cross the bipartition, each of the first three rows is adjacent to every column, and the full arc set is balanced at each vertex. No partition into nonempty separately balanced arc sets has the property that every block larger than four arcs has outgoing arcs from at most one of those first three rows.
-/

namespace TripleGap
open SixReduction Finset
abbrev Edge := Fin 24
abbrev Node := Fin 12
def row (v : Node) := decide (v.val < 6)
def start : Edge → Node :=
  ![1,6,2,6, 7,1,7,3, 0,8,2,8, 9,9,2,4, 0,1,10,10, 0,11,11,5]
def dest : Edge → Node :=
  ![6,0,6,3, 0,7,2,7, 8,1,8,4, 0,1,9,9, 10,10,2,5, 11,1,2,11]
def Separate (P : Multiset (Finset Edge)) :=
  ∀ B ∈ P, 4 < B.card → ∀ a ∈ B, ∀ b ∈ B, (start a).val < 3 →
    (start b).val < 3 → start a = start b
def Triples :=
  (∀ a, row (start a) ≠ row (dest a)) ∧
  (∀ a b, start a = start b → dest a = dest b → a = b) ∧
  (∀ a b, start a = dest b → dest a = start b → False) ∧
  (∀ i : Node, i.val < 3 → ∀ j : Node, 6 ≤ j.val →
    ∃ a, (start a = i ∧ dest a = j) ∨ (start a = j ∧ dest a = i))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
lemma layout : Triples := by unfold Triples; decide +kernel

lemma bal : Balanced start dest univ := by
  intro v
  fin_cases v <;> decide +kernel

variable {P : Multiset (Finset Edge)} {B T : Finset Edge} {a b c d : Edge}

lemma close (h : Part start dest P) (o : Separate P) (hB : B ∈ P)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : dest a = start b) (bc : dest b = start c) (cd : dest c = start d)
    (small : (start a).val < 3) (either : (start c).val < 3 ∨ (dest d).val < 3) :
    dest d = start a ∧ ((start c).val < 3 → B = {a,b,c,d}) := by
  have bt := (h.2 _ hB).2
  have x := layout.1
  have y := layout.2.2.1
  have p : a ≠ b := fun e => x a (congrArg row (by rw [ab,e]))
  have q : a ≠ c := fun e => y a b (by rw [bc,e]) ab
  have r : a ≠ d := by
    intro e
    have u := x b
    have v := x c
    have w := x a
    rw [← ab,bc] at u
    rw [cd,← e] at v
    cases h1 : row (start a) <;> cases h2 : row (dest a) <;> cases h3 : row (start c) <;> grind
  have u : b ≠ c := fun e => x b (congrArg row (by rw [bc,e]))
  have v : b ≠ d := fun e => y b c (by rw [cd,e]) bc
  have w : c ≠ d := fun e => x c (congrArg row (by rw [cd,e]))
  by_cases le : B.card ≤ 4
  · have sub : ({a,b,c,d} : Finset Edge) ⊆ B := by simp [insert_subset_iff,ha,hb,hc,hd]
    have eq := eq_of_subset_of_card_le sub (by simpa [p,q,r,u,v,w] using le)
    refine ⟨?_,fun _ => eq.symm⟩
    have f := bt (dest d)
    rw [← eq] at f
    have aa : a ∉ ({b,c,d} : Finset Edge) := by simp [p,q,r]
    have bb : b ∉ ({c,d} : Finset Edge) := by simp [u,v]
    have cc : c ∉ ({d} : Finset Edge) := by simp [w]
    unfold flow at f
    rw [sum_insert aa,sum_insert bb,sum_insert cc,sum_singleton,ab,bc,cd,if_pos rfl] at f
    by_contra ne
    rw [if_neg (Ne.symm ne)] at f
    omega
  have k := o B hB (by omega) a ha
  have ne : start c ≠ start a := fun e => y b a ab.symm (bc.trans e)
  rcases either with z|z
  · exact (ne (k c hc small z).symm).elim
  obtain ⟨e,he,de⟩ := bt.next hd
  exact ⟨de.trans (k e he small (by rw [← de]; exact z)).symm,
    fun sm => (ne (k c hc small sm).symm).elim⟩

lemma ownership (h : Part start dest P) (hB : B ∈ P) (hT : T ∈ P)
    (ba : a ∈ B) (ta : a ∈ T) : T = B := by
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hB
  rcases Multiset.mem_cons.mp hT with e|e
  · exact e
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem e
  exact (disjoint_left.mp (separated h) ba ta).elim

lemma exterior (h : Part start dest P) (o : Separate P)
    (f g u : Edge) (fg : dest f = start g)
    (fo : ∀ e, dest f = start e → e = g)
    (tail : ∀ i, dest i = start f → (start i).val < 3)
    (head : ∀ j, dest g = start j → (dest j).val < 3)
    (same : ∀ i j, dest i = start f → dest g = start j → dest j = start i →
      i = u ∨ j = u) (hB : B ∈ P) (hu : u ∈ B) : f ∈ B := by
  obtain ⟨T,hT,hf⟩ := occ_pos.mp (show 0 < occ P f by rw [h.1]; decide)
  have bt := (h.2 _ hT).2
  obtain ⟨e,he,fe⟩ := bt.next hf
  have eg := fo e fe
  subst e
  obtain ⟨i,hi,fi⟩ := bt.rev.next hf
  obtain ⟨j,hj,gj⟩ := bt.next he
  have ji := (close h o hT hi hf he hj fi.symm fg gj (tail _ fi.symm) (Or.inr (head _ gj))).1
  have ut : u ∈ T := (same i j fi.symm gj ji).elim (fun p => p ▸ hi) (fun p => p ▸ hj)
  exact (ownership h hB hT hu ut) ▸ hf

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
lemma no_block (h : Part start dest P) (o : Separate P) : False := by
  obtain ⟨B,hB,ba⟩ := occ_pos.mp (show 0 < occ P (0 : Edge) by rw [h.1]; decide)
  have bt := (h.2 B hB).2
  obtain ⟨b,hb,ab⟩ := bt.next ba
  obtain ⟨c,hc,bc⟩ := bt.next hb
  obtain ⟨d,hd,cd⟩ := bt.next hc
  have small : (start c).val < 3 ∨ (dest d).val < 3 := by
    have h1 : ∀ b, dest 0 = start b → b = 1 ∨ b = 3 := by decide +kernel
    rcases h1 b ab with rfl|rfl
    · exact Or.inl ((by decide +kernel : ∀ c, dest 1 = start c → (start c).val < 3) _ bc)
    · have e := (by decide +kernel : ∀ c, dest 3 = start c → c = 7) _ bc
      subst c
      exact Or.inr ((by decide +kernel : ∀ d, dest 7 = start d → (dest d).val < 3) _ cd)
  obtain ⟨da,eq⟩ := close h o hB ba hb hc hd ab bc cd (by decide +kernel) small
  have forced : ∀ b c d, dest 0 = start b → dest b = start c → dest c = start d →
      dest d = start 0 → (b = 1 ∧ c = 8 ∧ d = 9) ∨ (b = 1 ∧ c = 20 ∧ d = 21) := by
    decide +kernel
  rcases forced b c d ab bc cd da with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have u := exterior h o 11 15 8 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hc
    rw [eq (by decide +kernel)] at u
    exact (by decide +kernel : (11 : Edge) ∉ ({0,1,8,9} : Finset Edge)) u
  · have u := exterior h o 19 23 21 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hd
    rw [eq (by decide +kernel)] at u
    exact (by decide +kernel : (19 : Edge) ∉ ({0,1,20,21} : Finset Edge)) u

end TripleGap

open TripleGap SixReduction in
theorem not_bipartite_three_twin_separation :
    Triples ∧ Balanced TripleGap.start dest Finset.univ ∧
    ¬ ∃ P, Part TripleGap.start dest P ∧ Separate P := by
  exact ⟨TripleGap.layout,TripleGap.bal,fun ⟨_,h,o⟩ => TripleGap.no_block h o⟩
