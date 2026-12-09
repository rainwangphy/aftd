import AFTD.Prelude

/-!
# greedy_by_agent_prefix

Topic: mechanism_design   Node: 5f273f8facc7

Provenance: formalization of a published result. Source: arXiv:2612.01278, Algorithm 2 (GreedyByAgent). Agents are 0, ..., n-1; the value at m is the set S* after the first m agents, and the value at n is the output.

Definition. With U : Type*, [DecidableEq U] and n : ℕ implicit, greedy_by_agent_prefix takes, in this order, pick : Finset U → Finset U → Finset U, owner : U → Fin n, E : Finset U and a natural number, and returns a Finset U, by recursion on the natural number: greedy_by_agent_prefix pick owner E 0 = ∅, and greedy_by_agent_prefix pick owner E (a + 1) = P ∪ pick P (E.filter (fun e => (owner e : ℕ) = a)) where P = greedy_by_agent_prefix pick owner E a. That is, the set selected by GreedyByAgent after the agents 0, ..., a-1 have been processed in order, each agent a adding pick applied to the current set and the reported items of E owned by a.
-/

def greedy_by_agent_prefix {U : Type*} [DecidableEq U] {n : ℕ}
    (pick : Finset U → Finset U → Finset U) (owner : U → Fin n) (E : Finset U) : ℕ → Finset U
  | 0 => ∅
  | a + 1 => greedy_by_agent_prefix pick owner E a ∪
      pick (greedy_by_agent_prefix pick owner E a) (E.filter (fun e => (owner e : ℕ) = a))
