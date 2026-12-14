import AFTD.Prelude

/-!
# lu_root_binary_packing

Topic: graphs   Node: 57a40214aaef

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Prescribing the initial coefficients of compressed roots via two families of choices at split primes. See experiment 61088.

For any natural k there is a binary code of length 8k with at least 2^(2k) words and minimum pairwise Hamming distance at least k.
-/

private def lu_root_binary_packing_dist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

private def lu_root_binary_packing_ball {n : ℕ} (c : Fin n → Bool) (r : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => lu_root_binary_packing_dist x c ≤ r

private lemma lu_root_binary_packing_dist_comm {n : ℕ} (x y : Fin n → Bool) :
    lu_root_binary_packing_dist x y = lu_root_binary_packing_dist y x := by
  simp [lu_root_binary_packing_dist, ne_comm]

private lemma lu_root_binary_packing_weight_sum (n : ℕ) (c : Fin n → Bool) :
    (∑ x : Fin n → Bool, 4 ^ (Finset.univ.filter fun i => x i = c i).card) = 5 ^ n := by
  have hprod : ∀ x : Fin n → Bool,
      4 ^ ((Finset.univ.filter (fun i => x i = c i)).card) =
      ∏ i : Fin n, (if x i = c i then 4 else 1) := by
    intro x
    rw [Finset.prod_ite]
    simp [Finset.prod_const]
  calc
    (∑ x : Fin n → Bool, 4 ^ ((Finset.univ.filter (fun i => x i = c i)).card))
        = ∑ x : Fin n → Bool, ∏ i : Fin n, (if x i = c i then 4 else 1) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hprod x
    _ = ∏ i : Fin n, (∑ b : Bool, if b = c i then 4 else 1) := by
          rw [← Fintype.piFinset_univ]
          exact Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
            (fun i b => if b = c i then 4 else 1)
    _ = 5 ^ n := by
          simp only [Fintype.sum_bool]
          have hfac : ∀ i : Fin n,
              ((if true = c i then 4 else 1) + (if false = c i then 4 else 1)) = 5 := by
            intro i
            cases c i <;> simp
          trans ∏ _i : Fin n, (5:ℕ)
          · exact Finset.prod_congr rfl (fun i hi => hfac i)
          · simp [Finset.prod_const]

private lemma lu_root_binary_packing_ball_card_le (k : ℕ) (c : Fin (8*k) → Bool) :
    (lu_root_binary_packing_ball c k).card ≤ 2 ^ (6*k) := by
  set B : Finset (Fin (8*k) → Bool) := lu_root_binary_packing_ball c k
  have hB : ∀ x, x ∈ B ↔ lu_root_binary_packing_dist x c ≤ k := by
    intro x; simp [B, lu_root_binary_packing_ball]
  have hstep1 : B.card * 4^(7*k) ≤
      ∑ x ∈ B, 4 ^ (Finset.univ.filter fun i => x i = c i).card := by
    calc
      B.card * 4^(7*k) = ∑ x ∈ B, 4^(7*k) := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ B, 4 ^ (Finset.univ.filter fun i => x i = c i).card := by
        apply Finset.sum_le_sum
        intro x hx
        apply Nat.pow_le_pow_right (by norm_num : 0 < 4)
        have hd : lu_root_binary_packing_dist x c ≤ k := (hB x).mp hx
        have hsum : (Finset.univ.filter fun i => x i = c i).card +
            lu_root_binary_packing_dist x c = 8*k := by
          rw [lu_root_binary_packing_dist]
          have := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (8*k)))) (p := fun i => x i = c i)
          simpa using this
        omega
  have hstep2 : (∑ x ∈ B, 4 ^ (Finset.univ.filter fun i => x i = c i).card) ≤
      ∑ x : Fin (8*k) → Bool, 4 ^ (Finset.univ.filter fun i => x i = c i).card := by
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbound : B.card * 4^(7*k) ≤ 5^(8*k) := by
    calc
      B.card * 4^(7*k) ≤ ∑ x ∈ B, 4 ^ (Finset.univ.filter fun i => x i = c i).card := hstep1
      _ ≤ ∑ x : Fin (8*k) → Bool,
            4 ^ (Finset.univ.filter fun i => x i = c i).card := hstep2
      _ = 5^(8*k) := lu_root_binary_packing_weight_sum (8*k) c
  have hpow : 5^(8*k) ≤ 2^(6*k) * 4^(7*k) := by
    have h1 : (5:ℕ)^8 ≤ 2^20 := by norm_num
    have h2 : 5^(8*k) ≤ 2^(20*k) := by
      calc
        5^(8*k) = (5^8)^k := by rw [Nat.pow_mul]
        _ ≤ (2^20)^k := Nat.pow_le_pow_left h1 k
        _ = 2^(20*k) := by rw [Nat.pow_mul]
    have h4 : (4:ℕ)^(7*k) = 2^(14*k) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← Nat.pow_mul]
      congr 1
      ring
    calc
      5^(8*k) ≤ 2^(20*k) := h2
      _ = 2^(6*k) * 4^(7*k) := by
        rw [h4, ← Nat.pow_add]
        congr 1
        ring
  have hcancel : B.card ≤ 2^(6*k) := by
    apply Nat.le_of_mul_le_mul_right (c := 4^(7*k))
    · calc
        B.card * 4^(7*k) ≤ 5^(8*k) := hbound
        _ ≤ 2^(6*k) * 4^(7*k) := hpow
    · exact Nat.pow_pos (by norm_num : 0 < 4)
  exact hcancel

open Finset Classical in
theorem lu_root_binary_packing (k : ℕ) :
    ∃ W : Finset (Fin (8*k) → Bool), 2^(2*k) ≤ W.card ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → k ≤ (univ.filter fun i => x i ≠ y i).card := by
  classical
  let good (W : Finset (Fin (8*k) → Bool)) : Prop :=
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → k ≤ lu_root_binary_packing_dist x y
  let S : Finset (Finset (Fin (8*k) → Bool)) := Finset.univ.filter good
  have hS : S.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [S, good]
  obtain ⟨W, hWmem, hWmax⟩ := Finset.exists_max_image S Finset.card hS
  have hWgood : good W := (Finset.mem_filter.mp hWmem).2
  have hcover : ∀ x : Fin (8*k) → Bool,
      ∃ w ∈ W, lu_root_binary_packing_dist x w ≤ k := by
    intro x
    by_cases hx : x ∈ W
    · exact ⟨x, hx, by simp [lu_root_binary_packing_dist]⟩
    · by_contra h
      simp only [not_exists, not_and, not_le] at h
      have hxgood : good (insert x W) := by
        intro a ha b hb hab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with ha | ha
        · rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) hab
          · rw [ha]
            exact Nat.le_of_lt (h b hb)
        · rcases hb with hb | hb
          · rw [hb, lu_root_binary_packing_dist_comm a x]
            exact Nat.le_of_lt (h a ha)
          · exact hWgood a ha b hb hab
      have hmem : insert x W ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hxgood
      have hle := hWmax (insert x W) hmem
      rw [Finset.card_insert_of_notMem hx] at hle
      omega
  have hcover' : (Finset.univ : Finset (Fin (8*k) → Bool)) ⊆
      W.biUnion (fun w => lu_root_binary_packing_ball w k) := by
    intro x _
    obtain ⟨w, hw, hdist⟩ := hcover x
    exact Finset.mem_biUnion.mpr ⟨w, hw, by simp [lu_root_binary_packing_ball, hdist]⟩
  have hcard : (Finset.univ : Finset (Fin (8*k) → Bool)).card ≤ W.card * 2^(6*k) := by
    calc
      (Finset.univ : Finset (Fin (8*k) → Bool)).card
          ≤ (W.biUnion (fun w => lu_root_binary_packing_ball w k)).card :=
            Finset.card_le_card hcover'
      _ ≤ ∑ w ∈ W, (lu_root_binary_packing_ball w k).card := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ W, 2^(6*k) := by
        apply Finset.sum_le_sum
        intro w hw
        exact lu_root_binary_packing_ball_card_le k w
      _ = W.card * 2^(6*k) := by simp [Finset.sum_const]
  have huniv : (Finset.univ : Finset (Fin (8*k) → Bool)).card = 2^(8*k) := by
    simp
  have hmain : 2^(8*k) ≤ W.card * 2^(6*k) := by
    rw [← huniv]
    exact hcard
  have hpow : 2^(8*k) = 2^(2*k) * 2^(6*k) := by
    rw [← Nat.pow_add]
    congr 1
    ring
  have hfin : 2^(2*k) ≤ W.card := by
    apply Nat.le_of_mul_le_mul_right (c := 2^(6*k))
    · calc
        2^(2*k) * 2^(6*k) = 2^(8*k) := hpow.symm
        _ ≤ W.card * 2^(6*k) := hmain
    · exact Nat.pow_pos (by norm_num : 0 < 2)
  exact ⟨W, hfin, by
    intro x hx y hy hxy
    simpa [lu_root_binary_packing_dist] using hWgood x hx y hy hxy⟩
