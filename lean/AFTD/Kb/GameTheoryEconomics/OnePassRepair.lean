import AFTD.Prelude

/-!
# one_pass_repair

Topic: fair_division   Node: a36de75e5abc

Provenance: formalization of a published result. Source: arXiv:2612.18859, Section 5, Definition 5.2

The one-pass repair procedure: given an initial allocation A of m goods among n agents, a valuation profile v, and an ordering of agents, agents sequentially pick their favorite available good in a single pass, and all unchosen goods retain their assignments from A.
-/

open Classical in
/-- The one-pass repair allocation: each agent in order sequentially picks their favorite available good, and unchosen goods retain their owner in A. -/
noncomputable def one_pass_repair {m n : ℕ} (A : Fin m → Fin n) (v : Fin n → Fin m → ℝ)
    (order : List (Fin n)) : Fin m → Fin n := let step := fun (state : Finset (Fin m) × (Fin m → Fin n)) (i : Fin n) =>
    let (rem, cur) := state
    if h : rem.Nonempty then
      let g := Classical.choose (show ∃ g ∈ rem, ∀ h ∈ rem, v i h ≤ v i g from
        Finset.exists_max_image rem (v i) h)
      (rem.erase g, fun x => if x = g then i else cur x)
    else
      (rem, cur)
  (order.foldl step (Finset.univ, A)).2
