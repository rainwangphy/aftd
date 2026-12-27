import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412Tick
import AFTD.Kb.Tcs.AlternatingTransitiveCount

/-!
# op3412_rank_domination_at

Topic: combinatorics   Node: 81db6a7da2ec

Provenance: helper lemma. Auxiliary step for OP-3412, arXiv:2612.14000, Question 9.2(b).

There exist consecutive ranks in each colour and a list of all cross-colour arcs in nondecreasing rank sum with clocks synchronized at each event and final incidence counts equal to opposite class sizes. The event paths of length m, initialized at the vertices with those ranks as charges, are at least as numerous as alternating transitive m-sets.
-/

def op3412_rank_domination_at {n : ℕ} (m : ℕ) (T : Digraph (Fin n)) (c : Fin n → Bool) : Prop :=
  ∃ (a : Fin n → ℕ) (l : List (Fin n × Fin n)),
    (∀ b : Bool, Set.BijOn a (↑(Finset.univ.filter (fun x => c x = b)) : Set (Fin n))
      (↑(Finset.range (Finset.univ.filter (fun x => c x = b)).card) : Set ℕ)) ∧
    (∀ x y, (x,y) ∈ l ↔ T.Adj x y ∧ c x ≠ c y) ∧
    l.Pairwise (fun e f => a e.1 + a e.2 ≤ a f.1 + a f.2) ∧
    (∀ (p q : List (Fin n × Fin n)) (x y : Fin n), l = p ++ (x,y)::q →
      x ≠ y ∧ a x + (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
        a y + (p.filter (fun e => decide (e.1 = y ∨ e.2 = y))).length) ∧
    (∀ x, (l.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
      (Finset.univ.filter (fun y => c y ≠ c x)).card) ∧
    (let P := l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
     alternating_transitive_count T c m ≤ ∑ i, ((P i).filter (fun p => decide (p.1 = m))).length)
