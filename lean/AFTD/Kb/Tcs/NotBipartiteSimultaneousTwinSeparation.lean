import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteBalancedBlockUniqueExit

/-!
# not_bipartite_simultaneous_twin_separation

Topic: graphs   Node: 891d21d0bda8

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. IN-3425. Limitation on applying path separation in both parts of a bipartite graph, experiment 93207.

Take the partial board with rows ++---+, -++--+, .-+..., .--++., ....+-, ...+.-, with rows numbered 0 to 5 and columns 6 to 11. A plus points from a row to a column and a dot is absent. This simple bipartite orientation admits the given partition into a directed hexagon and four directed four-cycles. Rows 0 and 1 have identical neighbor sets, as do columns 7 and 8. There is no partition of its arcs into nonempty blocks balanced at each vertex such that every block with more than four arcs uses at most one of rows 0,1 and at most one of columns 7,8.
-/

namespace CrossTwins
open SixReduction Finset

abbrev Edge := Fin 22
abbrev Node := Fin 12
def src : Edge → Node :=
  ![0,6,1,7,2,8, 0,7,3,10, 0,11,5,9, 1,8,3,9, 1,11,4,10]
def dst : Edge → Node :=
  ![6,1,7,2,8,0, 7,3,10,0, 11,5,9,0, 8,3,9,1, 11,4,10,1]
def adj (u v : Node) : Prop := ∃ a, (src a = u ∧ dst a = v) ∨ (src a = v ∧ dst a = u)
def nice : Prop :=
  (∀ e, (src e).val < 6 ↔ 6 ≤ (dst e).val) ∧
  (∀ a b, src a = src b → dst a = dst b → a = b) ∧
  (∀ a b, src a = dst b → dst a = src b → False) ∧
  (∀ v, adj 0 v ↔ adj 1 v) ∧ (∀ v, adj 7 v ↔ adj 8 v)
def touch (B : Finset Edge) (v : Node) := ∃ e ∈ B, src e = v ∨ dst e = v
def apart (P : Multiset (Finset Edge)) : Prop :=
  ∀ B ∈ P, 4 < B.card →
    (touch B 0 → ¬ touch B 1) ∧ (touch B 7 → ¬ touch B 8)
def sample : Multiset (Finset Edge) :=
  ({0,1,2,3,4,5} : Finset Edge) ::ₘ {6,7,8,9} ::ₘ {10,11,12,13} ::ₘ {14,15,16,17} ::ₘ ({18,19,20,21} ::ₘ 0)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma proper : nice ∧ Part src dst sample := by
  constructor
  · unfold nice adj
    decide +kernel
  constructor
  · decide +kernel
  · intro B hB
    simp [sample] at hB
    rcases hB with rfl|rfl|rfl|rfl|rfl <;> constructor
    all_goals first | exact insert_nonempty _ _ | (intro v; fin_cases v <;> decide +kernel)

variable {P : Multiset (Finset Edge)} {B : Finset Edge} {a b : Edge}
lemma narrow (hb : Balanced src dst B) (le : B.card ≤ 4) (ha : a ∈ B) (hm : b ∈ B)
    (U : Finset Edge)
    (can : ∀ c d, dst c = src a → src d = dst b →
      ({c,a,b,d} : Finset Edge).card = 4 ∧ (flow src dst ({c,a,b,d} : Finset Edge) (dst d) = 0 → ({c,a,b,d} : Finset Edge) = U)) :
    B = U := by
  obtain ⟨c,hc,ac⟩ := hb.rev.next ha
  obtain ⟨d,hd,bd⟩ := hb.next hm
  obtain ⟨size,force⟩ := can c d ac.symm bd.symm
  have sub : ({c,a,b,d} : Finset Edge) ⊆ B := by simp [insert_subset_iff,hc,ha,hm,hd]
  have eq := eq_of_subset_of_card_le sub (le.trans_eq size.symm)
  refine eq.symm.trans (force ?_)
  rw [eq]
  exact hb _

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma conflict (h : Part src dst P) (e : apart P) : False := by
  obtain ⟨B,hB,f⟩ := occ_pos.mp (show 0 < occ P (0 : Edge) by rw [h.1]; decide)
  obtain ⟨T,hT,g⟩ := occ_pos.mp (show 0 < occ P (3 : Edge) by rw [h.1]; decide)
  have b := (h.2 B hB).2
  have t := (h.2 T hT).2
  obtain ⟨i,hi,oi⟩ := b.next f
  obtain ⟨j,hj,pj⟩ := t.next g
  have ei := (by decide +kernel : ∀ i, dst 0 = src i → i = 1) _ oi
  have ej := (by decide +kernel : ∀ j, dst 3 = src j → j = 4) _ pj
  subst i j
  have bs : B.card ≤ 4 := le_of_not_gt fun l => (e B hB l).1
    ⟨0,f,Or.inl rfl⟩ ⟨1,hi,Or.inr rfl⟩
  have ts : T.card ≤ 4 := le_of_not_gt fun l => (e T hT l).2
    ⟨3,g,Or.inl rfl⟩ ⟨4,hj,Or.inr rfl⟩
  have eq := narrow b bs f hi {5,0,1,14} (by decide +kernel)
  have et := narrow t ts g hj {6,3,4,5} (by decide +kernel)
  subst B T
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hB
  rcases Multiset.mem_cons.mp hT with no|mem
  · exact (by decide +kernel : ({6,3,4,5} : Finset Edge) ≠ {5,0,1,14}) no
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem mem
  exact disjoint_left.mp (separated h) (show (5 : Edge) ∈ ({5,0,1,14} : Finset Edge) by decide +kernel) (by decide +kernel)

end CrossTwins

open SixReduction CrossTwins in
theorem not_bipartite_simultaneous_twin_separation :
    CrossTwins.nice ∧ Part CrossTwins.src CrossTwins.dst CrossTwins.sample ∧
    ¬ ∃ P, Part CrossTwins.src CrossTwins.dst P ∧ CrossTwins.apart P := by
  exact ⟨CrossTwins.proper.1,CrossTwins.proper.2,fun ⟨_,h,e⟩ => CrossTwins.conflict h e⟩
