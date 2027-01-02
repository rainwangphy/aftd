import AFTD.Prelude
import AFTD.Kb.Tcs.StLongerPathOfRows

/-!
# st_reverse_exchange

Topic: graphs   Node: 438a78d79b76

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

On positions 0 through n with rows R, suppose one row contains i,j and a distinct row contains k,l, with i<k≤j<l≤n and k−i+l−j≤3. There is a strictly longer injective route from 0 to n along consecutive positions and row incidences.
-/

set_option maxHeartbeats 1200000

theorem st_reverse_exchange {ι : Type*} {n : ℕ} (R : ι → Finset ℕ)
    (a b : ι) (ab : a ≠ b) (i j k l : ℕ)
    (ia : i ∈ R a) (ja : j ∈ R a) (kb : k ∈ R b) (lb : l ∈ R b)
    (ik : i < k) (kj : k ≤ j) (jl : j < l) (ln : l ≤ n)
    (sum : k-i + (l-j) ≤ 3) : STRoute.Gain n R := by
  -- The last index of the descending run is q, including when k = j.
  let q := i + 2 + (j-k)
  let m := q + 2 + (n-l)
  have hq : q = i + 2 + (j-k) := rfl
  have hm : m = q + 2 + (n-l) := rfl
  let z : ℕ → ℕ ⊕ ι := fun t =>
    if t ≤ i then .inl t
    else if t = i+1 then .inr a
    else if t ≤ q then .inl (k + (q-t))
    else if t = q+1 then .inr b
    else .inl (l + (t-(q+2)))
  have pre (t : ℕ) (h : t ≤ i) : z t = .inl t := by
    dsimp only [z]
    rw [if_pos h]
  have atA : z (i+1) = .inr a := by simp [z]
  have mid (t : ℕ) (lo : i+2 ≤ t) (hi : t ≤ q) :
      z t = .inl (k + (q-t)) := by
    dsimp only [z]
    rw [if_neg (show ¬ t ≤ i by omega), if_neg (show t ≠ i+1 by omega), if_pos hi]
  have atB : z (q+1) = .inr b := by
    dsimp only [z]
    rw [if_neg (show ¬ q+1 ≤ i by omega), if_neg (show q+1 ≠ i+1 by omega),
      if_neg (show ¬ q+1 ≤ q by omega), if_pos rfl]
  have post (t : ℕ) (h : q+2 ≤ t) : z t = .inl (l + (t-(q+2))) := by
    dsimp only [z]
    rw [if_neg (show ¬ t ≤ i by omega), if_neg (show t ≠ i+1 by omega),
      if_neg (show ¬ t ≤ q by omega), if_neg (show t ≠ q+1 by omega)]
  refine ⟨m,z,by omega,pre 0 (Nat.zero_le i),?_,?_,?_,?_⟩
  · rw [post m (by omega), show l + (m-(q+2)) = n by omega]
  · intro t ht p e
    dsimp only [z] at e
    split_ifs at e <;> simp at e <;> omega
  · intro t ht
    by_cases h : t < i
    · rw [pre t h.le, pre (t+1) h]
      exact Or.inl rfl
    by_cases hi : t = i
    · subst t
      rw [pre i le_rfl, atA]
      exact ia
    by_cases ha : t = i+1
    · subst t
      rw [atA, mid (i+1+1) (by omega) (by omega),
        show k + (q-(i+1+1)) = j by omega]
      exact ja
    by_cases hm' : t < q
    · rw [mid t (by omega) hm'.le, mid (t+1) (by omega) hm']
      exact Or.inr (by omega)
    by_cases he : t = q
    · subst t
      rw [mid q (by omega) le_rfl, atB, show k + (q-q) = k by omega]
      exact kb
    by_cases hb : t = q+1
    · subst t
      rw [atB, post (q+1+1) (by omega), show l + (q+1+1-(q+2)) = l by omega]
      exact lb
    rw [post t (by omega), post (t+1) (by omega)]
    exact Or.inl (by omega)
  · intro s t hst ht e
    dsimp only [z] at e
    split_ifs at e <;> simp [ab, Ne.symm ab] at e <;> omega
