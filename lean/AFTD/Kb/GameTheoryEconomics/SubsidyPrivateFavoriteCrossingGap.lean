import AFTD.Prelude

/-!
# subsidy_private_favorite_crossing_gap

Topic: fair_division   Node: dc862aa59396

Provenance: original. Related work: OP-4525, IN-3117. Experiments 85148, 85153, 85156 and 85166 on pairing the goods of a maximum singleton assignment with the remaining goods.

There exist natural number score columns for three rows and six goods, namely three private favorites H0, H1, H2 and three other goods D, D, E, with columns Pj and Qj for pairing Hj respectively with D and E. In row i the value of Hi is seven and all five other singletons score strictly below seven. Each pair scores at most each endpoint. For three columns let W be maximum assignment welfare over the six permutations. In each menu with free Hi and E and pairs Pj and Pk, or free Hi and D and pairs Qj and Pk or Pj and Qk, where (i,j,k) cycles through (0,1,2), the smaller W on omitting a pair is strictly below the larger W on omitting a singleton.
-/

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem subsidy_private_favorite_crossing_gap :
    ∃ (H P Q : Fin 3 → Fin 3 → ℕ) (D E : Fin 3 → ℕ),
      let W := fun (a b c : Fin 3 → ℕ) =>
        max (a 0 + max (b 1 + c 2) (b 2 + c 1))
          (max (a 1 + max (b 0 + c 2) (b 2 + c 0))
               (a 2 + max (b 0 + c 1) (b 1 + c 0)))
      let loses := fun (x y b c : Fin 3 → ℕ) =>
        min (W x y b) (W x y c) < max (W b c x) (W b c y)
      let failsAt := fun (i j k : Fin 3) =>
        loses (H i) E (P j) (P k) ∧ loses (H i) D (Q j) (P k) ∧
        loses (H i) D (P j) (Q k)
      (∀ i, H i i = 7 ∧ D i < 7 ∧ E i < 7 ∧ ∀ j, j ≠ i → H j i < 7) ∧
      (∀ i j, P j i ≤ min (H j i) (D i) ∧ Q j i ≤ min (H j i) (E i)) ∧
      failsAt 0 1 2 ∧ failsAt 1 2 0 ∧ failsAt 2 0 1 := by
  refine ⟨![![7,4,3],![3,7,4],![4,3,7]],
    ![![0,4,0],![3,5,1],![4,1,0]],
    ![![0,0,3],![1,0,4],![2,3,5]], ![6,5,2], ![2,6,5], ?_⟩
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩
