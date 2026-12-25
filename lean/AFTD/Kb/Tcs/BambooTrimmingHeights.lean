import AFTD.Prelude

/-!
# bamboo_trimming_heights

Topic: online_algorithms   Node: 2c212fce1b3d

Provenance: formalization of a published result. Source: arXiv:2612.39661

For a positive natural number n (with [NeZero n]) and rational growth rates rate : Fin n → ℚ, bamboo_trimming_heights rate is the sequence ℕ → Fin n → ℚ of pre-cut heights under greedy trimming, where at step t = 0 the heights equal rate (the heights after the first growth round from initial height 0), and at step t + 1 the tallest bamboo at step t (breaking ties by smallest index) is cut to 0 and all bamboos grow by rate.
-/

/-- The pre-cut bamboo heights at discrete time step t under greedy trimming, starting from height 0 and growing at step 0. -/
def bamboo_trimming_heights {n : ℕ} [NeZero n] (rate : Fin n → ℚ) : ℕ → (Fin n → ℚ)
  | 0 => rate
  | t + 1 =>
    let prev := bamboo_trimming_heights rate t
    let c : Fin n := Fin.foldl n (fun best i => if prev best < prev i then i else best) ⟨0, NeZero.pos n⟩
    fun i => (if i = c then 0 else prev i) + rate i
