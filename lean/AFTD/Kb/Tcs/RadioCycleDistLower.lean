import AFTD.Prelude

/-!
# radio_cycle_dist_lower

Topic: graphs   Node: 326e7c152029

Provenance: helper lemma. IN-3653, OP-385. Helper for multi_radio_cycle_eventual_upper, arXiv:2610.25863 Conjecture 2. The construction extends the periodic path labels in Proposition 4.4 using the spare-label sweep of experiments 95288 and 95423, replayed in 95540.

For any two vertices x,y of the cycle, graph distance is at least the difference y−x of their representatives or at least n+x−y. When x≤y this gives the shorter cyclic separation as a lower bound.
-/

theorem radio_cycle_dist_lower {n : ℕ} (x y : Fin n) :
    y.val ≤ x.val + (SimpleGraph.cycleGraph n).dist x y ∨
    n + x.val ≤ y.val + (SimpleGraph.cycleGraph n).dist x y := by
  have step {a b : Fin n} (e : (a - b).val = 1) :
      a.val = b.val + 1 ∨ n + a.val = b.val + 1 := by
    by_cases ab : b ≤ a
    · rw [Fin.sub_val_of_le ab] at e
      omega
    · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)] at e
      omega
  have bound {a b : Fin n} (p : (SimpleGraph.cycleGraph n).Walk a b) :
      (b.val ≤ a.val + p.length ∨ n + a.val ≤ b.val + p.length) ∧
      (a.val ≤ b.val + p.length ∨ n + b.val ≤ a.val + p.length) := by
    induction p with
    | nil => simp
    | cons edge _ ih =>
      rw [SimpleGraph.Walk.length_cons]
      rcases SimpleGraph.cycleGraph_adj'.mp edge with e | e
      · have he := step e
        omega
      · have he := step e
        omega
  obtain ⟨p, hp⟩ := (SimpleGraph.cycleGraph_preconnected x y).exists_walk_length_eq_dist
  rw [← hp]
  exact (bound p).1
