import AFTD.Prelude
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs

/-!
# op1056_edist_eq_hamming_dist

Topic: combinatorics   Node: 27f0388d9a79

Provenance: helper lemma. step towards op1056_replacement_pair_implies_recursive_bound

The graph distance in the Cartesian product of complete graphs with alphabets a equals the Hamming distance of the coordinate tuples.
-/

theorem op1056_edist_eq_hamming_dist
    (n : ℕ) (a : Fin n → ℕ) (u v : (i : Fin n) → Fin (a i)) :
    (cartesian_product_complete_graphs a).edist u v = (hammingDist u v : ℕ∞) := by
  classical
  let G := cartesian_product_complete_graphs a
  let W := (i : Fin n) → Fin (a i)
  have ha (x y : W) (h : G.Adj x y) : hammingDist x y=1 := by
    obtain ⟨i,hd,hs⟩ := h
    have he : (Finset.univ.filter (fun k => x k≠y k))={i} := by
      ext k; by_cases e : k=i
      · subst k; simp [hd]
      · simp [hs k e,e]
    simp [hammingDist,he]
  have lower {x y : W} (p : G.Walk x y) : hammingDist x y ≤ p.length := by
    induction p with
    | nil => simp
    | @cons z w t h p ih =>
      have h₁ := hammingDist_triangle z w t
      rw [ha _ _ h] at h₁
      simp only [SimpleGraph.Walk.length_cons]; omega
  change G.edist u v = _
  apply le_antisymm
  · suffices ∀ d (x : W),hammingDist x v=d → G.edist x v≤(d:ℕ∞) from this _ u rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hx
      by_cases e : x=v
      · subst x; simp
      have hh : ∃ i,x i≠v i := by by_contra! h; exact e (funext h)
      obtain ⟨i,hi⟩ := hh
      let y := Function.update x i (v i)
      have adj : G.Adj x y := ⟨i,by simpa [y] using hi,fun j hj => by simp [y,hj]⟩
      have h₁ : G.edist x y ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl adj)
      have he : (Finset.univ.filter (fun k => y k≠v k))=(Finset.univ.filter (fun k => x k≠v k)).erase i := by
        ext k; by_cases hk : k=i
        · subst k; simp [y]
        · simp [y,hk]
      have hd : hammingDist y v + 1=d := by
        change (Finset.univ.filter _).card+1=_
        rw [he,←hx]; exact Finset.card_erase_add_one (by simpa using hi)
      have h₂ := ih (hammingDist y v) (by omega) y rfl
      have ht := G.edist_triangle (u:=x) (v:=y) (w:=v)
      calc G.edist x v ≤ G.edist x y + G.edist y v := ht
           _ ≤ 1+(hammingDist y v:ℕ∞) := add_le_add h₁ h₂
           _ = _ := by exact_mod_cast (by omega : 1+hammingDist y v=d)
  · unfold SimpleGraph.edist; apply le_iInf; intro p; exact_mod_cast lower p
