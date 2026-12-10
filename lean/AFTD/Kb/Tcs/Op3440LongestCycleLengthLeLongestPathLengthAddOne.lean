import AFTD.Prelude

/-!
# op3440_longest_cycle_length_le_longest_path_length_add_one

Topic: graphs   Node: 2d6efbb7e775

Provenance: helper lemma. Step of the proof of Theorem 1 of arXiv:2612.14683 (Intersection of a longest path and a longest cycle) (p ≥ c - 1), serving OP-3440.

Let G be a simple graph on a vertex type V, let P : G.Walk u v be a walk such that every path Q : G.Walk x y of G (between any two vertices x, y) has Q.length ≤ P.length, and let C : G.Walk w w be a cycle of G. Then C.length ≤ P.length + 1: opening the cycle at an edge gives a path with one edge fewer.
-/

theorem op3440_longest_cycle_length_le_longest_path_length_add_one {V : Type*}
    (G : SimpleGraph V) {u v w : V} (P : G.Walk u v)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle) :
    C.length ≤ P.length + 1 := by
  have h_tail_path := hC.isPath_tail
  have h_tail_len := C.length_tail_add_one hC.not_nil
  have h_le := hPmax C.snd w C.tail h_tail_path
  omega
