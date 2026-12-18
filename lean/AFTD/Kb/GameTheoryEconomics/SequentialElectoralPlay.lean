import AFTD.Prelude

/-!
# sequential_electoral_play

Topic: equilibria   Node: d0fc6ad4d62e

Provenance: formalization of a published result. Source: arXiv:2612.23214, Section 2, specialized to the uniform electorate on [0,1]. Pure strategies are functions of the full history. Each player moves once.

Define sequential play for a pure strategy profile σ mapping lists of optional real actions to optional real actions, a natural number k of additional moves, and a history h which is a list of optional real actions. Apply the k-fold function iterate of t ↦ t ++ [σ t] to h. Return the resulting full list including h, without checking validity.
-/

def sequential_electoral_play (σ : List (Option ℝ) → Option ℝ) (k : ℕ)
    (h : List (Option ℝ)) : List (Option ℝ) :=
  (fun t : List (Option ℝ) => t ++ [σ t])^[k] h
