import AFTD.Prelude

/-!
# counter_rotating_cycle_flows_escape_counterexample

Topic: graphs   Node: 84f2e0e91bfd

Provenance: helper lemma. Independent finite obstruction to a proposed routing criterion for arXiv:2611.06275, Conjecture 4.5 (OP-1169).

One token on a four-cycle must move once clockwise, from 3 to 0, while another starting at 2 must circle counterclockwise and return. Both proposed first and last moves of both tokens are locally feasible. With residual capacity one at every site, every interleaving collides.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem counter_rotating_cycle_flows_escape_counterexample :
    let admissible (p q : Fin 4) := p≠q
    admissible 3 2 ∧ admissible 0 2 ∧
    (admissible (3+1) 2 ∧ admissible 3 (2-1)) ∧
    (admissible (0-1) 2 ∧ admissible 0 (2+1)) ∧
    ∀ j : Fin 5, ∃ t : Fin 6,
      ¬admissible (if j.val < t.val then 0 else 3)
        (2 - Fin.ofNat 4 (if j.val < t.val then t.val-1 else t.val)) := by
  decide
