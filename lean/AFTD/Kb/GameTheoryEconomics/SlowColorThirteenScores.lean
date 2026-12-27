import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxSuperadditive
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono

/-!
# slow_color_thirteen_scores

Topic: combinatorial_games   Node: 1ecd690469dd

Provenance: helper lemma. Step for slow_color_two_degenerate_chain, OP-4562, Hexagon 2612.07336v1 Question 7.1, second part. Reuses the block from sum_color_cost_degenerate_three_block_counterexample.

In any finite simple graph containing 13 distinct vertices numbered 0 through 12 with all edges required by the thirteen adjacency masks in the statement, the slow-color cost on these vertices is at least 26. This block duplicates the root of the 12-vertex block as a second nonadjacent vertex with neighbors 1 and 6.
-/

set_option maxHeartbeats 1000000

/-! Two nonadjacent copies of the root of the twelve-vertex block. The finite
strategy is the lower-bound certificate of OP-4562, experiment 82258. -/

open Finset in
theorem slow_color_thirteen_strategy
    (P : Finset (Fin 13) → ℕ → Prop)
    (base : ∀ (S : Finset (Fin 13)) t, t ≤ S.card → P S t)
    (join : ∀ {A B a b} (S : Finset (Fin 13)) (t : ℕ),
      P A a → P B b → Disjoint A B ∧ A ⊆ S ∧ B ⊆ S ∧ t ≤ a+b → P S t)
    (mark : ∀ {L : List (Finset (Fin 13) × ℕ)} (S : Finset (Fin 13)) (M : List (Fin 13)) (t : ℕ),
      (∀ c ∈ L, P c.1 c.2) →
      M.toFinset ⊆ S ∧ (∀ c ∈ L, c.1 ⊆ S ∧ t ≤ M.toFinset.card + c.2) ∧ (∀ I ∈ M.sublists,
        (∀ x ∈ I, ∀ y ∈ I, ((![1312,7744,1408,640,1152,257,7682,1052,1573,330,471,66,66] : Fin 13 → ℕ) x).testBit y.val = false) →
        ∃ c ∈ L, ∀ i ∈ I, i ∉ c.1) → P S t) :
    P univ 26 := by
  have nil : ∀ c ∈ ([] : List (Finset (Fin 13) × ℕ)), P c.1 c.2 := by simp
  have cons {S t} {L : List (Finset (Fin 13) × ℕ)} (s : P S t)
      (l : ∀ c ∈ L, P c.1 c.2) : ∀ c ∈ (S,t)::L, P c.1 c.2 := by
    intro c hc
    rcases List.mem_cons.mp hc with eq|e
    · subst c; exact s
    · exact l c e
  have h1 := base {0} 1 (by decide +kernel)
  have h2 := base {1} 1 (by decide +kernel)
  have h4 := base {2} 1 (by decide +kernel)
  have h8 := base {3} 1 (by decide +kernel)
  have h16 := base {4} 1 (by decide +kernel)
  have h32 := base {5} 1 (by decide +kernel)
  have h33 := mark {0,5} [0,5] 3 (cons h32 (cons h1 nil)) (by decide +kernel)
  have h37 := join {0,2,5} 4 h33 h4 (by decide +kernel)
  have h64 := base {6} 1 (by decide +kernel)
  have h66 := mark {1,6} [1,6] 3 (cons h64 (cons h2 nil)) (by decide +kernel)
  have h128 := base {7} 1 (by decide +kernel)
  have h132 := mark {2,7} [2,7] 3 (cons h128 (cons h4 nil)) (by decide +kernel)
  have h136 := mark {3,7} [3,7] 3 (cons h128 (cons h8 nil)) (by decide +kernel)
  have h144 := mark {4,7} [4,7] 3 (cons h128 (cons h16 nil)) (by decide +kernel)
  have h256 := base {8} 1 (by decide +kernel)
  have h257 := mark {0,8} [0,8] 3 (cons h256 (cons h1 nil)) (by decide +kernel)
  have h288 := mark {5,8} [5,8] 3 (cons h256 (cons h32 nil)) (by decide +kernel)
  have h289 := mark {0,5,8} [0,5,8] 6 (cons h288 (cons h257 (cons h33 nil))) (by decide +kernel)
  have h421 := join {0,2,5,7,8} 9 h289 h132 (by decide +kernel)
  have h425 := join {0,3,5,7,8} 9 h289 h136 (by decide +kernel)
  have h437 := join {0,2,4,5,7,8} 10 h421 h16 (by decide +kernel)
  have h512 := base {9} 1 (by decide +kernel)
  have h514 := mark {1,9} [1,9] 3 (cons h512 (cons h2 nil)) (by decide +kernel)
  have h520 := mark {3,9} [3,9] 3 (cons h512 (cons h8 nil)) (by decide +kernel)
  have h553 := join {0,3,5,9} 6 h33 h520 (by decide +kernel)
  have h557 := join {0,2,3,5,9} 7 h37 h520 (by decide +kernel)
  have h573 := join {0,2,3,4,5,9} 8 h557 h16 (by decide +kernel)
  have h576 := mark {6,9} [6,9] 3 (cons h512 (cons h64 nil)) (by decide +kernel)
  have h578 := mark {1,6,9} [1,6,9] 6 (cons h576 (cons h514 (cons h66 nil))) (by decide +kernel)
  have h611 := join {0,1,5,6,9} 9 h33 h578 (by decide +kernel)
  have h615 := join {0,1,2,5,6,9} 10 h611 h4 (by decide +kernel)
  have h623 := join {0,1,2,3,5,6,9} 11 h615 h8 (by decide +kernel)
  have h639 := join {0,1,2,3,4,5,6,9} 12 h623 h16 (by decide +kernel)
  have h1024 := base {10} 1 (by decide +kernel)
  have h1025 := mark {0,10} [0,10] 3 (cons h1024 (cons h1 nil)) (by decide +kernel)
  have h1026 := mark {1,10} [1,10] 3 (cons h1024 (cons h2 nil)) (by decide +kernel)
  have h1028 := mark {2,10} [2,10] 3 (cons h1024 (cons h4 nil)) (by decide +kernel)
  have h1040 := mark {4,10} [4,10] 3 (cons h1024 (cons h16 nil)) (by decide +kernel)
  have h1088 := mark {6,10} [6,10] 3 (cons h1024 (cons h64 nil)) (by decide +kernel)
  have h1090 := mark {1,6,10} [1,6,10] 6 (cons h1088 (cons h1026 (cons h66 nil))) (by decide +kernel)
  have h1123 := join {0,1,5,6,10} 9 h33 h1090 (by decide +kernel)
  have h1152 := mark {7,10} [7,10] 3 (cons h1024 (cons h128 nil)) (by decide +kernel)
  have h1156 := mark {2,7,10} [2,7,10] 6 (cons h1152 (cons h1028 (cons h132 nil))) (by decide +kernel)
  have h1189 := join {0,2,5,7,10} 9 h33 h1156 (by decide +kernel)
  have h1280 := mark {8,10} [8,10] 3 (cons h1024 (cons h256 nil)) (by decide +kernel)
  have h1281 := mark {0,8,10} [0,8,10] 6 (cons h1280 (cons h1025 (cons h257 nil))) (by decide +kernel)
  have h1317 := join {0,2,5,8,10} 9 h289 h1028 (by decide +kernel)
  have h1325 := join {0,2,3,5,8,10} 10 h1317 h8 (by decide +kernel)
  have h1341 := join {0,2,3,4,5,8,10} 11 h1325 h16 (by decide +kernel)
  have h1417 := join {0,3,7,8,10} 9 h1281 h136 (by decide +kernel)
  have h1441 := join {0,5,7,8,10} 9 h289 h1152 (by decide +kernel)
  have h1449 := join {0,3,5,7,8,10} 10 h1417 h32 (by decide +kernel)
  have h1593 := join {0,3,4,5,9,10} 9 h553 h1040 (by decide +kernel)
  have h1643 := join {0,1,3,5,6,9,10} 12 h1123 h520 (by decide +kernel)
  have h1663 := mark {0,1,2,3,4,5,6,9,10} [2,4,10] 15 (cons h639 (cons h1643 nil)) (by decide +kernel)
  have h1701 := join {0,2,5,7,9,10} 10 h1189 h512 (by decide +kernel)
  have h1953 := join {0,5,7,8,9,10} 10 h1441 h512 (by decide +kernel)
  have h2048 := base {11} 1 (by decide +kernel)
  have h3497 := join {0,3,5,7,8,10,11} 11 h1449 h2048 (by decide +kernel)
  have h3641 := join {0,3,4,5,9,10,11} 10 h1593 h2048 (by decide +kernel)
  have h3749 := join {0,2,5,7,9,10,11} 11 h1701 h2048 (by decide +kernel)
  have h4001 := join {0,5,7,8,9,10,11} 11 h1953 h2048 (by decide +kernel)
  have h4096 := base {12} 1 (by decide +kernel)
  have h4098 := mark {1,12} [1,12] 3 (cons h4096 (cons h2 nil)) (by decide +kernel)
  have h4131 := join {0,1,5,12} 6 h33 h4098 (by decide +kernel)
  have h4135 := join {0,1,2,5,12} 7 h4131 h4 (by decide +kernel)
  have h4160 := mark {6,12} [6,12] 3 (cons h4096 (cons h64 nil)) (by decide +kernel)
  have h4162 := mark {1,6,12} [1,6,12] 6 (cons h4160 (cons h4098 (cons h66 nil))) (by decide +kernel)
  have h4195 := join {0,1,5,6,12} 9 h33 h4162 (by decide +kernel)
  have h4387 := join {0,1,5,8,12} 9 h289 h4098 (by decide +kernel)
  have h4449 := join {0,5,6,8,12} 9 h289 h4160 (by decide +kernel)
  have h4451 := join {0,1,5,6,8,12} 12 h289 h4162 (by decide +kernel)
  have h4455 := join {0,1,2,5,6,8,12} 13 h4451 h4 (by decide +kernel)
  have h4463 := join {0,1,2,3,5,6,8,12} 14 h4455 h8 (by decide +kernel)
  have h4479 := join {0,1,2,3,4,5,6,8,12} 15 h4463 h16 (by decide +kernel)
  have h4519 := join {0,1,2,5,7,8,12} 12 h4387 h132 (by decide +kernel)
  have h4523 := join {0,1,3,5,7,8,12} 12 h4387 h136 (by decide +kernel)
  have h4535 := join {0,1,2,4,5,7,8,12} 13 h4519 h16 (by decide +kernel)
  have h4583 := join {0,1,2,5,6,7,8,12} 15 h4451 h132 (by decide +kernel)
  have h4585 := join {0,3,5,6,7,8,12} 12 h425 h4160 (by decide +kernel)
  have h4587 := join {0,1,3,5,6,7,8,12} 15 h4451 h136 (by decide +kernel)
  have h4595 := join {0,1,4,5,6,7,8,12} 15 h4451 h144 (by decide +kernel)
  have h4597 := join {0,2,4,5,6,7,8,12} 13 h437 h4160 (by decide +kernel)
  have h4599 := join {0,1,2,4,5,6,7,8,12} 16 h4583 h16 (by decide +kernel)
  have h4651 := join {0,1,3,5,9,12} 9 h4131 h520 (by decide +kernel)
  have h4655 := join {0,1,2,3,5,9,12} 10 h4135 h520 (by decide +kernel)
  have h4671 := join {0,1,2,3,4,5,9,12} 11 h4655 h16 (by decide +kernel)
  have h4733 := join {0,2,3,4,5,6,9,12} 11 h573 h4160 (by decide +kernel)
  have h5047 := join {0,1,2,4,5,7,8,9,12} 14 h4535 h512 (by decide +kernel)
  have h5109 := join {0,2,4,5,6,7,8,9,12} 14 h4597 h512 (by decide +kernel)
  have h5287 := join {0,1,2,5,7,10,12} 12 h4131 h1156 (by decide +kernel)
  have h5349 := join {0,2,5,6,7,10,12} 12 h1189 h4160 (by decide +kernel)
  have h5351 := join {0,1,2,5,6,7,10,12} 15 h4195 h1156 (by decide +kernel)
  have h5415 := join {0,1,2,5,8,10,12} 12 h4387 h1028 (by decide +kernel)
  have h5423 := join {0,1,2,3,5,8,10,12} 13 h5415 h8 (by decide +kernel)
  have h5439 := join {0,1,2,3,4,5,8,10,12} 14 h5423 h16 (by decide +kernel)
  have h5501 := join {0,2,3,4,5,6,8,10,12} 14 h1341 h4160 (by decide +kernel)
  have h5539 := join {0,1,5,7,8,10,12} 12 h4387 h1152 (by decide +kernel)
  have h5601 := join {0,5,6,7,8,10,12} 12 h4449 h1152 (by decide +kernel)
  have h5603 := join {0,1,5,6,7,8,10,12} 15 h4451 h1152 (by decide +kernel)
  have h5691 := join {0,1,3,4,5,9,10,12} 12 h4651 h1040 (by decide +kernel)
  have h5753 := join {0,3,4,5,6,9,10,12} 12 h1593 h4160 (by decide +kernel)
  have h6527 := join {0,1,2,3,4,5,6,8,11,12} 16 h4479 h2048 (by decide +kernel)
  have h6643 := join {0,1,4,5,6,7,8,11,12} 16 h4595 h2048 (by decide +kernel)
  have h6655 := mark {0,1,2,3,4,5,6,7,8,11,12} [2,3,7] 19 (cons h6527 (cons h6643 nil)) (by decide +kernel)
  have h7095 := join {0,1,2,4,5,7,8,9,11,12} 15 h5047 h2048 (by decide +kernel)
  have h7157 := join {0,2,4,5,6,7,8,9,11,12} 15 h5109 h2048 (by decide +kernel)
  have h7159 := mark {0,1,2,4,5,6,7,8,9,11,12} [1,6,9,11] 19 (cons h4599 (cons h7095 (cons h7157 nil))) (by decide +kernel)
  have h7487 := join {0,1,2,3,4,5,8,10,11,12} 15 h5439 h2048 (by decide +kernel)
  have h7549 := join {0,2,3,4,5,6,8,10,11,12} 15 h5501 h2048 (by decide +kernel)
  have h7551 := mark {0,1,2,3,4,5,6,8,10,11,12} [1,6,10,11] 19 (cons h4479 (cons h7487 (cons h7549 nil))) (by decide +kernel)
  have h7593 := join {0,3,5,7,8,10,11,12} 12 h3497 h4096 (by decide +kernel)
  have h7595 := mark {0,1,3,5,7,8,10,11,12} [1,10,11] 15 (cons h4523 (cons h7593 nil)) (by decide +kernel)
  have h7657 := mark {0,3,5,6,7,8,10,11,12} [6,10,11] 15 (cons h4585 (cons h7593 nil)) (by decide +kernel)
  have h7659 := mark {0,1,3,5,6,7,8,10,11,12} [1,6,10,11] 19 (cons h4587 (cons h7595 (cons h7657 nil))) (by decide +kernel)
  have h7737 := join {0,3,4,5,9,10,11,12} 11 h3641 h4096 (by decide +kernel)
  have h7743 := mark {0,1,2,3,4,5,9,10,11,12} [1,2,10,11] 15 (cons h4671 (cons h5691 (cons h7737 nil))) (by decide +kernel)
  have h7805 := mark {0,2,3,4,5,6,9,10,11,12} [2,6,10,11] 15 (cons h4733 (cons h5753 (cons h7737 nil))) (by decide +kernel)
  have h7807 := mark {0,1,2,3,4,5,6,9,10,11,12} [1,6,11,12] 19 (cons h1663 (cons h7743 (cons h7805 nil))) (by decide +kernel)
  have h7845 := join {0,2,5,7,9,10,11,12} 12 h3749 h4096 (by decide +kernel)
  have h7847 := mark {0,1,2,5,7,9,10,11,12} [1,9,11] 15 (cons h5287 (cons h7845 nil)) (by decide +kernel)
  have h7909 := mark {0,2,5,6,7,9,10,11,12} [6,9,11] 15 (cons h5349 (cons h7845 nil)) (by decide +kernel)
  have h7911 := mark {0,1,2,5,6,7,9,10,11,12} [1,6,9,11] 19 (cons h5351 (cons h7847 (cons h7909 nil))) (by decide +kernel)
  have h8097 := join {0,5,7,8,9,10,11,12} 12 h4001 h4096 (by decide +kernel)
  have h8099 := mark {0,1,5,7,8,9,10,11,12} [1,9,11] 15 (cons h5539 (cons h8097 nil)) (by decide +kernel)
  have h8161 := mark {0,5,6,7,8,9,10,11,12} [6,9,11] 15 (cons h5601 (cons h8097 nil)) (by decide +kernel)
  have h8163 := mark {0,1,5,6,7,8,9,10,11,12} [1,6,9,11] 19 (cons h5603 (cons h8099 (cons h8161 nil))) (by decide +kernel)
  have h8191 := mark univ [2,3,4,7,8,9,10] 26 (cons h6655 (cons h7159 (cons h7551 (cons h7659 (cons h7807 (cons h7911 (cons h8163 nil))))))) (by decide +kernel)
  exact h8191

open Finset

theorem slow_color_thirteen_scores {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Fin 13 → V) (inj : Function.Injective e)
    (edges : ∀ x y : Fin 13, ((![1312,7744,1408,640,1152,257,7682,1052,1573,330,471,66,66] : Fin 13 → ℕ) x).testBit y.val = true → G.Adj (e x) (e y)) :
    26 ≤ sumColorCost.aux G (univ.image e).card (univ.image e) le_rfl := by
  classical
  let P := fun (A : Finset (Fin 13)) (t : ℕ) =>
    t ≤ sumColorCost.aux G (A.image e).card (A.image e) le_rfl
  apply slow_color_thirteen_strategy P
  · intro S t le
    obtain ⟨I,n,hn,_,_,_,b⟩ :=
      slow_color_aux_reply G (S.image e) (S.image e) Subset.rfl _ le_rfl
    have sub := le.trans (le_of_eq (card_image_of_injective S inj).symm)
    exact sub.trans ((Nat.le_add_right _ _).trans b)
  · intro A B a b S t pa pb h
    obtain ⟨dj,ha,hb,le⟩ := h
    have dis : Disjoint (A.image e) (B.image e) := by
      apply disjoint_left.mpr
      intro v h1 h2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
      obtain ⟨y,hy,eq⟩ := mem_image.mp h2
      exact disjoint_left.mp dj hx (inj eq ▸ hy)
    exact le.trans ((Nat.add_le_add pa pb).trans (slow_color_aux_superadditive G
      (A.image e) (B.image e) (S.image e) (image_subset_image ha) (image_subset_image hb) dis
      _ _ _ le_rfl le_rfl le_rfl))
  · intro L S M t marked h
    obtain ⟨ms,price,cover⟩ := h
    obtain ⟨J,n,hn,jm,_,jj,b⟩ :=
      slow_color_aux_reply G (S.image e) (M.toFinset.image e) (image_subset_image ms) _ le_rfl
    let I := M.filter fun x => e x ∈ J
    have ind : ∀ x ∈ I, ∀ y ∈ I, ((![1312,7744,1408,640,1152,257,7682,1052,1573,330,471,66,66] : Fin 13 → ℕ) x).testBit y.val = false := by
      intro x hx y hy
      by_contra! bad
      have g := edges x y (by simpa using bad)
      exact jj (of_decide_eq_true (List.mem_filter.mp hx).2) (of_decide_eq_true (List.mem_filter.mp hy).2) g.ne g
    obtain ⟨c,cl,remain⟩ := cover I (List.mem_sublists.mpr (List.filter_sublist)) ind
    obtain ⟨csub,bound⟩ := price c cl
    have sub : c.1.image e ⊆ S.image e \ J := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have xs := csub hx
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ xs,?_⟩
      intro ex
      obtain ⟨z,zm,eq⟩ := mem_image.mp (jm ex)
      exact remain x (List.mem_filter.mpr ⟨List.mem_toFinset.mp (inj eq ▸ zm),decide_eq_true ex⟩) hx
    rw [card_image_of_injective _ inj] at b
    exact bound.trans ((Nat.add_le_add_left ((marked c cl).trans
      (slow_color_aux_mono G _ _ _ _ sub le_rfl hn)) _).trans b)
