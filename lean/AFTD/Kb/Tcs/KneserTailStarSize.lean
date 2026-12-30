import AFTD.Prelude

/-!
# kneser_tail_star_size

Topic: combinatorics   Node: ddf1fe89a949

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For a point p of Fin m the number of a-sets containing p plus binomial(m−1,a) is binomial(m,a).
-/

open Finset in
theorem kneser_tail_star_size {m : ℕ} (p : Fin m) (a : ℕ) :
    ((powersetCard a (univ : Finset (Fin m))).filter (fun X => p ∈ X)).card +
      (m-1).choose a = m.choose a := by
  let U := powersetCard a (univ : Finset (Fin m))
  have he : U.filter (fun X => p ∉ X) = powersetCard a (univ.erase p) := by
    ext X
    simp [U,subset_erase,and_comm]
  have h := card_filter_add_card_filter_not (s := U) (fun X => p ∈ X)
  rw [he,card_powersetCard,card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin] at h
  simpa only [U,card_powersetCard,card_univ,Fintype.card_fin] using h
