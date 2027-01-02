import AFTD.Prelude
import AFTD.Kb.Tcs.StLongerPathOfRows

/-!
# st_insert_exchange

Topic: graphs   Node: 601e01e19496

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

On positions 0 through n with rows R, any row containing consecutive positions i,i+1 within this interval gives a longer injective route with fixed ends.
-/

theorem st_insert_exchange {ι : Type*} {n : ℕ} (R : ι → Finset ℕ)
    (a : ι) (i : ℕ) (hi : i ∈ R a) (hj : i+1 ∈ R a)
    (hn : i < n) : STRoute.Gain n R := by
  let z : ℕ → ℕ ⊕ ι := fun t =>
    if t ≤ i then .inl t else if t = i+1 then .inr a else .inl (t-1)
  have pre (t : ℕ) (h : t ≤ i) : z t = .inl t := by
    dsimp only [z]
    rw [if_pos h]
  have atA : z (i+1) = .inr a := by simp [z]
  have post (t : ℕ) (h : i+2 ≤ t) : z t = .inl (t-1) := by
    dsimp only [z]
    rw [if_neg (show ¬ t ≤ i by omega), if_neg (show t ≠ i+1 by omega)]
  refine ⟨n+1,z,by omega,pre 0 (Nat.zero_le i),?_,?_,?_,?_⟩
  · rw [post (n+1) (by omega), show n+1-1 = n by omega]
  · intro t ht p e
    dsimp only [z] at e
    split_ifs at e <;> simp at e <;> omega
  · intro t ht
    by_cases h : t < i
    · rw [pre t h.le, pre (t+1) h]
      exact Or.inl rfl
    by_cases he : t = i
    · subst t
      rw [pre i le_rfl, atA]
      exact hi
    by_cases ha : t = i+1
    · subst t
      rw [atA, post (i+1+1) (by omega), show i+1+1-1 = i+1 by omega]
      exact hj
    rw [post t (by omega), post (t+1) (by omega)]
    exact Or.inl (by omega)
  · intro s t hst ht e
    dsimp only [z] at e
    split_ifs at e <;> simp at e <;> omega
