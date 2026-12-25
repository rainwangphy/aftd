import AFTD.Prelude

/-!
# bamboo_trimming_step

Topic: online_algorithms   Node: ec54a575cf6d

Provenance: formalization of a published result. Source: arXiv:2612.39661

For a positive natural number n (with [NeZero n]), given rational growth rates rate : Fin n → ℚ and pre-cut rational heights h : Fin n → ℚ, one step of greedy bamboo trimming produces the next pre-cut rational heights: a tallest bamboo (breaking ties by choosing the smallest index in Fin n) is cut to height 0, and each bamboo i then grows by rate i.
-/

/-- Computes pre-cut bamboo heights at the next time step under greedy trimming: the tallest bamboo (breaking ties by smallest index) is cut to 0, and all bamboos grow by their rates. -/
def bamboo_trimming_step {n : ℕ} [NeZero n] (rate : Fin n → ℚ) (h : Fin n → ℚ) : Fin n → ℚ :=
  let c : Fin n := Fin.foldl n (fun best i => if h best < h i then i else best) ⟨0, NeZero.pos n⟩
  fun i => (if i = c then 0 else h i) + rate i
