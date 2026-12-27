import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraObstruction
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraRunner
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_two_extra_marked

Topic: fair_division   Node: 8414b2c5766f

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare Theorem 2 of https://hexagonmath.org/2612.03439v2 at n+2 items. The singleton matching and comparison conditions are additional hypotheses here.

With n ≥ 2 agents and n+2 items suppose a matching gives each agent a distinct singleton worth at least empty. Each pair is strictly preferred to the assigned singleton by at most one agent. There is a complete allocation satisfying EF1 with one deletion total per comparison.
-/

open EfMarks Ef1SmallPairs in
theorem ef1_two_extra_marked {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → Finset (Fin (n+2)) → ℝ)
    (q : Fin n → Fin (n+2)) (hq : Function.Injective q)
    (hpos : ∀ i, v i ∅ ≤ v i {q i})
    (hpair : ∀ d e, d ≠ e → ∀ i j, i ≠ j →
       v i {d,e} ≤ v i {q i} ∨ v j {d,e} ≤ v j {q j}) :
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
  obtain ⟨i,j,hij,hi,hj⟩ := (obstruction hn ho s hv).1
  exact (hpair d e b.ne i j hij).elim (fun h => hi.not_ge (h.trans (hm i)))
    (fun h => hj.not_ge (h.trans (hm j)))
