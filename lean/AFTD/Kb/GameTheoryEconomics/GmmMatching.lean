import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmRk
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# gmm_matching

Topic: social_choice   Node: 931a8bd5efa5

Provenance: formalization of a published result. Source: arXiv:2612.16854:170

For natural numbers n with [Nonempty (Fin n)] and k, valuation profile v : Fin n → Fin n → NNReal, and linear orders succ : Fin n → LinearOrder (Fin n), gmm_matching n k v succ is a bijection Fin n ≃ Fin n chosen via Classical.epsilon to extend the partial matching M_partial produced by Mechanism 3.1 across k-1 threshold levels.
-/

/-- The Geometric Maximal Matching mechanism (Mechanism 3.1) returning a perfect matching. -/
noncomputable def gmm_matching (n k : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) : Fin n ≃ Fin n := let topItem (ord : LinearOrder (Fin n)) : Fin n := @Finset.max' (Fin n) ord Finset.univ Finset.univ_nonempty
  let B := Finset.univ.sup' Finset.univ_nonempty (fun i => v i (topItem (succ i)))
  let i_star : Fin n := Classical.epsilon (fun i : Fin n =>
    (∀ j : Fin n, v j (topItem (succ j)) ≤ v i (topItem (succ i))) ∧
    (∀ j : Fin n, j < i → v j (topItem (succ j)) < v i (topItem (succ i))))
  let M0 : List (Fin n × Fin n) := [(i_star, topItem (succ i_star))]
  let processAgent (τ : NNReal) (M : List (Fin n × Fin n)) (i : Fin n) : List (Fin n × Fin n) :=
    if i ∈ (M.map Prod.fst).toFinset then M
    else
      let avail := Finset.univ \ (M.map Prod.snd).toFinset
      if h : avail.Nonempty then
        let a := @Finset.max' (Fin n) (succ i) avail h
        if v i a ≥ τ then (i, a) :: M else M
      else M
  let processLevel (τ : NNReal) (M : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
    (List.finRange n).foldl (processAgent τ) M
  let threshold (ℓ : ℕ) : NNReal := B / (Real.toNNReal (gmm_rk n k) ^ ℓ)
  let M_partial := (List.range (k - 1)).foldl (fun M ℓ => processLevel (threshold (ℓ + 1)) M) M0
  Classical.epsilon (fun M : Fin n ≃ Fin n => ∀ i a, (i, a) ∈ M_partial → M i = a)
