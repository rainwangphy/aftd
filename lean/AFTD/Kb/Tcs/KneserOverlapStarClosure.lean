import AFTD.Prelude

/-!
# kneser_overlap_star_closure

Topic: combinatorics   Node: ccbd0ae465fe

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Joint changes of both colors at a shared endpoint. Experiments 94450, 94453 and 94459.

On subsets of an h-set let a,b be antitone natural cutoffs decreasing by at most one per insertion. Assume a(T)+a(T complement)≤p+1 and k+a(T complement)≤|T|+p+b(T) when k≤|T|+p+q. Let Z miss x, with b(Z)=J<q, k+a(Z complement)=|Z|+p+J and a(Z complement)<a((Z+x) complement). For every Y contained in Z with b(Y)≤J these three relations persist. If a(Y)+a(Y complement)=p+1 then inserting x also decreases a at Y.
-/

open Finset in
theorem kneser_overlap_star_closure {h p q k J : ℕ}
    (a b : Finset (Fin h) → ℕ)
    (ha : ∀ T, a T + a Tᶜ ≤ p+1)
    (la : ∀ T U, a T ≤ a U + (U \ T).card)
    (lb : ∀ T U, b T ≤ b U + (U \ T).card)
    (strip : ∀ T, k ≤ T.card+p+q → k+a Tᶜ ≤ T.card+p+b T)
    (x : Fin h) (Z : Finset (Fin h)) (hx : x ∉ Z) (hj : J < q)
    (rank : k+a Zᶜ = Z.card+p+J)
    (pivot : a Zᶜ < a (insert x Z)ᶜ) (flat : b Z = J) :
    ∀ Y, Y ⊆ Z → b Y ≤ J →
      b Y = J ∧
      k+a Yᶜ = Y.card+p+J ∧ a Yᶜ < a (insert x Y)ᶜ ∧
      (a Y + a Yᶜ = p+1 → a (insert x Y) < a Y) := by
  intro Y hY bY
  have rev (T U : Finset (Fin h)) (sub : T ⊆ U) :
      a Uᶜ + T.card ≤ a Tᶜ + U.card := by
    have e := la Uᶜ Tᶜ
    rw [show Tᶜ \ Uᶜ = U \ T by ext; simp [and_comm]] at e
    have := card_sdiff_add_card_eq_card sub
    omega
  have feasible : k ≤ Y.card+p+q := by
    by_contra! hn
    have le : k - (p+q) ≤ Z.card := by omega
    obtain ⟨V,hv,_,hV⟩ := exists_subsuperset_card_eq hY
      (show Y.card ≤ k-(p+q) by omega) le
    have i := lb V Y
    rw [sdiff_eq_empty_iff_subset.mpr hv,card_empty] at i
    have j := strip V (by omega)
    omega
  have j := lb Z Y
  rw [sdiff_eq_empty_iff_subset.mpr hY,card_empty] at j
  have e := strip Y feasible
  have r := rev Y Z hY
  have i := rev (insert x Y) (insert x Z) (insert_subset_insert x hY)
  rw [card_insert_of_notMem (show x ∉ Y from fun hy => hx (hY hy)),
    card_insert_of_notMem hx] at i
  have d := ha (insert x Y)
  omega
