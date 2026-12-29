import AFTD.Prelude

/-!
# subsidy_ternary_row_transfer_cycle

Topic: fair_division   Node: 10ff59edc288

Provenance: original. Related work: OP-4525, IN-3117. Experiments 86646, 86649 and 86656 on moving a low good from a challenged pair to the omitted singleton while respecting one prescribed cut.

There exist five free columns X and five attached columns B indexed by Fin 5, and a single low column L, all with four natural-number entries. Each B(j) is at most both X(j) and L in every coordinate. Every X(j) is strictly above L in coordinate zero. All eleven columns have coordinate one in {0,2}, coordinate two in {0,7}, and coordinate three in {0,3,6}. Write W for maximum total value over the 24 assignments of four columns to distinct coordinates. For indices x,y,b,c, compare W on B(b), B(c), B(4), X(y) to W on X(x), B(c), B(4), X(y). For the four tuples (0,2,1,3), (2,1,3,0), (1,3,0,2), (3,0,2,1), the two scores are respectively (13,12), (16,15), (12,11), (15,14), each strictly decreasing. With three identical copies of L available for the attachments, transferring from b onto x leaves b and y free. Thus the free sets in order are 02, 12, 13, 03 and back to 02.
-/

set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 1500000

theorem subsidy_ternary_row_transfer_cycle :
    ∃ (X B : Fin 5 → Fin 4 → ℕ) (L : Fin 4 → ℕ),
      let levels := fun (a : Fin 4 → ℕ) =>
        (a 1 = 0 ∨ a 1 = 2) ∧ (a 2 = 0 ∨ a 2 = 7) ∧
        (a 3 = 0 ∨ a 3 = 3 ∨ a 3 = 6)
      let W₃ := fun (a b c : Fin 4 → ℕ) =>
        max (a 1 + max (b 2 + c 3) (b 3 + c 2))
          (max (a 2 + max (b 1 + c 3) (b 3 + c 1))
               (a 3 + max (b 1 + c 2) (b 2 + c 1)))
      let W := fun (a b c d : Fin 4 → ℕ) =>
        max (max (a 0 + W₃ b c d) (b 0 + W₃ a c d))
            (max (c 0 + W₃ a b d) (d 0 + W₃ a b c))
      let challenge := fun (x y b c : Fin 5) (s t : ℕ) =>
        W (B b) (B c) (B 4) (X y) = s ∧ W (X x) (B c) (B 4) (X y) = t ∧ t < s
      (∀ j i, B j i ≤ min (X j i) (L i)) ∧
      (∀ j, L 0 < X j 0) ∧ levels L ∧ (∀ j, levels (X j) ∧ levels (B j)) ∧
      challenge 0 2 1 3 13 12 ∧ challenge 2 1 3 0 16 15 ∧
      challenge 1 3 0 2 12 11 ∧ challenge 3 0 2 1 15 14 := by
  refine ⟨![![1,2,7,0],![6,2,0,6],![1,2,7,0],![1,0,0,3],![1,0,0,0]],
    ![![0,0,7,0],![0,2,0,6],![0,2,0,0],![0,0,0,3],![0,0,0,0]],
    ![0,2,7,6], ?_⟩
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
