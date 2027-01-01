import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPathOfOrder
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# path_avoidance_balanced_partition

Topic: graphs   Node: 78f035515707

Provenance: helper lemma. OP-4818, Conjecture 1.2 and Problem 3.1 of arXiv:2612.48394, https://arxiv.org/pdf/2612.48394#page=4. Theorem 2.1 establishes the bound for paths on eight vertices. The proposed bound for all larger orders is a conjecture. Balanced search lemma for the path-isolation counterexamples. The depth-first stack method for long paths is classical, see https://arxiv.org/abs/1507.00205.

In a finite simple graph with decidable adjacency, let D be a vertex set meeting every path of positive order k, with chords allowed. There are disjoint anticomplete sets A and B of equal size outside D, and a set C of fewer than k vertices, such that the sum of the sizes of A, B, C and D is at least the order of the graph.
-/

namespace PathAvoidanceDFS
open Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D A B : Finset V} {P : List V}
set_option maxHeartbeats 1000000

/-- Finished vertices, unseen vertices and a stack with the active vertex first. -/
structure State (G : SimpleGraph V) (D A B : Finset V) (P : List V) : Prop where
  size : Fintype.card V ≤ A.card + B.card + P.length + D.card
  sep : Disjoint A B
  cut : ∀ x∈A, ∀ y∈B, ¬G.Adj x y
  finished : Disjoint A D
  unseen : ∀ y∈B, y∉D
  stack : ∀ y∈P, y∉A ∧ y∉B ∧ y∉D
  distinct : P.Nodup
  chain : P.IsChain G.Adj

theorem State.push [DecidableEq V] (w : State G D A B P) {y : V} (hy : y∈B)
    (step : (y :: P).IsChain G.Adj) : State G D A (B.erase y) (y :: P) := by
  have fresh : y∉P := fun yp => (w.stack y yp).2.1 hy
  refine ⟨?_,w.sep.mono_right (erase_subset y B),
    fun x hx z hz => w.cut x hx z (mem_of_mem_erase hz),w.finished,
    fun z hz => w.unseen z (mem_of_mem_erase hz),?_,List.nodup_cons.mpr ⟨fresh,w.distinct⟩,step⟩
  · rw [card_erase_of_mem hy,List.length_cons]
    have := w.size
    omega
  intro z hz
  rcases List.mem_cons.mp hz with rfl|zp
  · exact ⟨fun za => disjoint_left.mp w.sep za hy,notMem_erase _ _,w.unseen _ hy⟩
  obtain ⟨za,zb,zd⟩ := w.stack z zp
  exact ⟨za,fun e => zb (mem_of_mem_erase e),zd⟩

theorem State.pop [DecidableEq V] {x : V} (w : State G D A B (x :: P))
    (stop : ¬∃ y∈B, (y :: x :: P).IsChain G.Adj) :
    State G D (insert x A) B P := by
  obtain ⟨xa,xb,xd⟩ := w.stack x List.mem_cons_self
  obtain ⟨xp,nd⟩ := List.nodup_cons.mp w.distinct
  refine ⟨?_,?_,?_,?_,w.unseen,?_,nd,w.chain.tail⟩
  · have size := w.size
    rw [List.length_cons] at size
    rw [card_insert_of_notMem xa]
    omega
  · apply disjoint_left.mpr
    intro z hz
    rcases mem_insert.mp hz with rfl|za
    · exact xb
    exact disjoint_left.mp w.sep za
  · intro z hz y hy e
    rcases mem_insert.mp hz with eq|za
    · subst z
      exact stop ⟨y,hy,List.isChain_cons_cons.mpr ⟨e.symm,w.chain⟩⟩
    exact w.cut z za y hy e
  · apply disjoint_left.mpr
    intro z hz
    rcases mem_insert.mp hz with rfl|za
    · exact xd
    exact disjoint_left.mp w.finished za
  · intro z hz
    obtain ⟨za,zb,zd⟩ := w.stack z (List.mem_cons_of_mem x hz)
    refine ⟨?_,zb,zd⟩
    intro hit
    rcases mem_insert.mp hit with rfl|h
    · exact xp hz
    exact za h

/-- Each push or pop decreases the excess of unseen over finished vertices by one. -/
theorem balance (n : ℕ) (w : State G D A B P) (gap : B.card = A.card+n) :
    ∃ A' B' P', State G D A' B' P' ∧ A'.card=B'.card := by
  classical
  induction n generalizing A B P with
  | zero => exact ⟨A,B,P,w,by omega⟩
  | succ n ih =>
    by_cases step : ∃ y∈B, (y :: P).IsChain G.Adj
    · obtain ⟨y,hy,h⟩ := step
      exact ih (w.push hy h) (by rw [card_erase_of_mem hy]; omega)
    cases P with
    | nil =>
      obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < B.card)
      exact (step ⟨y,hy,List.isChain_singleton y⟩).elim
    | cons x P =>
      have xa := (w.stack x List.mem_cons_self).1
      exact ih (w.pop step) (by rw [card_insert_of_notMem xa]; omega)

theorem State.short {k : ℕ} (w : State G D A B P)
    (hp : ∀ p : Fin k → V, simple_graph_is_path_of_order G k p → ∃ i, p i ∈ D) :
    P.length < k := by
  by_contra! le
  let p (i : Fin k) := P.get ⟨i.val,lt_of_lt_of_le i.isLt le⟩
  have path : simple_graph_is_path_of_order G k p := by
    constructor
    · intro i j e
      change P.get ⟨i.val,lt_of_lt_of_le i.isLt le⟩ =
        P.get ⟨j.val,lt_of_lt_of_le j.isLt le⟩ at e
      exact Fin.ext (congrArg (fun a : Fin P.length => a.val) (w.distinct.injective_get e))
    intro i hi
    exact List.isChain_iff_getElem.mp w.chain i (lt_of_lt_of_le hi le)
  obtain ⟨i,hi⟩ := hp p path
  exact (w.stack (p i) (List.get_mem P ⟨i.val,lt_of_lt_of_le i.isLt le⟩)).2.2 hi

end PathAvoidanceDFS

theorem path_avoidance_balanced_partition {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (_hk : 0<k) (D : Finset V)
    (hp : ∀ p : Fin k → V, simple_graph_is_path_of_order G k p → ∃ i, p i ∈ D) :
    ∃ A B C : Finset V, A.card=B.card ∧ C.card < k ∧
      Fintype.card V ≤ A.card + B.card + C.card + D.card ∧ Disjoint A B ∧
      (∀ x∈A, ∀ y∈B, ¬G.Adj x y) ∧ Disjoint A D ∧ Disjoint B D := by
  classical
  let U := Finset.univ \ D
  have init : PathAvoidanceDFS.State G D ∅ U [] := by
    have size := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    refine ⟨?_,by simp,by simp,by simp,fun _ h => (Finset.mem_sdiff.mp h).2,by simp,by simp,.nil⟩
    simpa [U] using size.ge
  obtain ⟨A,B,P,w,eq⟩ := PathAvoidanceDFS.balance U.card init (by simp)
  refine ⟨A,B,P.toFinset,eq,?_,?_,w.sep,w.cut,w.finished,
    Finset.disjoint_left.mpr (fun ⦃z⦄ hz => w.unseen z hz)⟩
  · rw [List.toFinset_card_of_nodup w.distinct]
    exact w.short hp
  rw [List.toFinset_card_of_nodup w.distinct]
  exact w.size
