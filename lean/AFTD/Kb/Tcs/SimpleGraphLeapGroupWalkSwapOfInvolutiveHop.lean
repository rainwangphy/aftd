import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsHop
import AFTD.Kb.Tcs.SimpleGraphLeapGroup

/-!
# simple_graph_leap_group_walk_swap_of_involutive_hop

Topic: graphs   Node: c2ea0ad805f0

Provenance: helper lemma. Helper for OP-300, arXiv:2610.18463 Question 5.4, IN-2648. Prior family classification in Leap groups of prisms and hypercubes, 2026-11-27, https://the-omega-institute.github.io/trureturing-mdbook/Problems/schachner-udell-2026-question-5-4.html . Here we use a single involutive adjacency-preserving hop for the whole graph.

Let G be a simple graph with decidable vertex equality and let t be an involutive permutation sending every vertex to a neighbor and preserving adjacency. For any walk w from x to y, its leap group contains the transposition of x and y if w has even length, and the transposition of t(x) and y if w has odd length. A swap with coincident arguments means the identity.
-/

theorem simple_graph_leap_group_walk_swap_of_involutive_hop
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : Equiv.Perm V)
    (ht : simple_graph_is_hop G t) (hi : Function.Involutive t)
    (ha : ∀ x y, G.Adj x y → G.Adj (t x) (t y))
    {x y : V} (w : G.Walk x y) :
    (Even w.length → Equiv.swap x y ∈ simple_graph_leap_group G) ∧
    (¬ Even w.length → Equiv.swap (t x) y ∈ simple_graph_leap_group G) := by
  have cross : ∀ a b, G.Adj a b → Equiv.swap a (t b) ∈ simple_graph_leap_group G := by
    intro a b h
    have ht' : t ∈ simple_graph_leap_group G := Subgroup.subset_closure ht
    have hh : simple_graph_is_hop G (t * Equiv.swap a (t b)) := by
      intro z
      rw [Equiv.Perm.mul_apply]
      by_cases hz : z = a
      · rw [hz, Equiv.swap_apply_left, hi]
        exact h
      by_cases hb : z = t b
      · rw [hb, Equiv.swap_apply_right]
        exact ha _ _ h.symm
      rw [Equiv.swap_apply_of_ne_of_ne hz hb]
      exact ht z
    have hs : t * Equiv.swap a (t b) ∈ simple_graph_leap_group G := Subgroup.subset_closure hh
    simpa using (simple_graph_leap_group G).mul_mem ((simple_graph_leap_group G).inv_mem ht') hs
  induction w with
  | nil => simp; exact (simple_graph_leap_group G).one_mem
  | @cons u v z h w ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, not_not]
    constructor
    · intro hodd
      exact SubmonoidClass.swap_mem_trans _ (cross _ _ h) (ih.2 hodd)
    · intro heven
      have h' := cross _ _ h.symm
      rw [Equiv.swap_comm] at h'
      exact SubmonoidClass.swap_mem_trans _ h' (ih.1 heven)
