import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraObstruction
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraRunner
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_two_extra_anchor

Topic: fair_division   Node: 694da1319f27

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare Theorem 2 of https://hexagonmath.org/2612.03439v2 at n+2 items. The singleton matching and comparison conditions are additional hypotheses here.

With n ≥ 2 agents and n+2 items suppose a matching gives each agent a distinct singleton worth at least empty. One agent receives a favorite singleton which it ranks weakly above every pair. There is a complete allocation satisfying EF1 with one deletion total per comparison.
-/

open EfMarks Ef1SmallPairs in
theorem ef1_two_extra_anchor {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → Finset (Fin (n+2)) → ℝ)
    (q : Fin n → Fin (n+2)) (hq : Function.Injective q)
    (hpos : ∀ i, v i ∅ ≤ v i {q i})
    (r : Fin n)
    (hs : ∀ x, v r {x} ≤ v r {q r})
    (hpairs : ∀ x y, x ≠ y → v r {x,y} ≤ v r {q r}) :
    ∃ a : Fin (n+2) → Fin n, ∀ i j : Fin n,
      let A : Fin n → Finset (Fin (n+2)) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  change Solution v
  by_contra ho
  obtain ⟨p,hp,hm,he⟩ := improve v q hq
  obtain ⟨d,e,b⟩ := leftovers hp
  have hv (i) := (hpos i).trans (hm i)
  have s : Start v p d e := ⟨b,he,fresh hp he d b.left,fresh hp he e b.right,
    fun a => .inl (hv a)⟩
  have htop : Top v p r := fun a => (hs _).trans (hm r)
  exact ((obstruction hn ho s hv).2 r htop).not_ge ((hpairs _ _ b.ne).trans (hm r))
