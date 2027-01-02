import AFTD.Prelude

/-!
# not_st_always_local_exchange

Topic: graphs   Node: 0643dbe19a47

Provenance: original. Related work: IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

It is false that every cover of positions 0 through 13 by seven rows of at least three positions admits either a row with consecutive positions or an ordered pair of distinct rows with contacts i,j and k,l respectively satisfying i<k≤j<l and k−i+l−j≤3.
-/

namespace STRoute

def fourteen : Fin 7 → Finset ℕ :=
  ![{1,3,5}, {2,8,10}, {5,9,13}, {4,10,13}, {0,6,12}, {3,5,7}, {0,11,13}]

private lemma noInsert : ∀ a, ∀ i ∈ fourteen a, i+1 ∉ fourteen a := by
  decide +kernel

-- A profitable reversal has both gaps positive and each gap at most two.
set_option maxHeartbeats 2000000 in
private lemma noReverse :
    ∀ a b, ∀ i ∈ fourteen a, ∀ k ∈ fourteen b, i < k → k ≤ i+2 →
      ∀ j ∈ fourteen a, k ≤ j → ∀ l ∈ fourteen b, j < l → 3 < k-i + (l-j) := by
  decide +kernel

end STRoute

open STRoute

theorem not_st_always_local_exchange :
    ¬ (∀ R : Fin 7 → Finset ℕ,
      (∀ r, R r ⊆ Finset.range 14) → (∀ r, 3 ≤ (R r).card) →
      (∀ i ≤ 13, ∃ r, i ∈ R r) →
      (∃ a i, i ∈ R a ∧ i+1 ∈ R a) ∨
      (∃ a b, a ≠ b ∧ ∃ i j k l : ℕ,
        i ∈ R a ∧ j ∈ R a ∧ k ∈ R b ∧ l ∈ R b ∧
        i < k ∧ k ≤ j ∧ j < l ∧ k-i + (l-j) ≤ 3)) := by
  intro universal
  have bounds : ∀ r, fourteen r ⊆ Finset.range 14 := by decide +kernel
  have size : ∀ r, 3 ≤ (fourteen r).card := by decide +kernel
  have cover : ∀ i : Fin 14, ∃ r, i.val ∈ fourteen r := by decide +kernel
  rcases universal fourteen bounds size (fun i hi => cover ⟨i,by omega⟩) with
    ⟨a,i,hi,hj⟩ | ⟨a,b,_,i,j,k,l,ia,ja,kb,lb,ik,kj,jl,cost⟩
  · exact noInsert a i hi hj
  · exact (noReverse a b i ia k kb ik (by omega) j ja kj l lb jl).not_ge cost
