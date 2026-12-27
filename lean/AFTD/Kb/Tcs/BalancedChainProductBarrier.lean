import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainSmallTrial
import AFTD.Kb.Tcs.BalancedChainLargeTrial
import AFTD.Kb.Tcs.BalancedChainRandomZeros
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_product_barrier

Topic: combinatorics   Node: 6c5a0a138d96

Provenance: original. Related work: Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For every natural C and all sufficiently large d, take any n at least d and any finite list of trials. At each time from zero through d each trial has two families of subsets of 2n labels. Suppose the sum over trials and times of the products of their two sizes is at most C times d squared. Then there is a set Y of n labels for which no single trial admits two inclusion-increasing sequences indexed by the naturals, choosing one member of each family through time d, with disjoint sets at time d, such that for all times i < j ≤ d each sequence adds exactly j minus i labels and together the two increments contain at most j minus i members of Y.
-/

open Finset in
theorem balanced_chain_product_barrier_trial (C H M n0 : ℕ)
    (hC : C + 1 ≤ H)
    (hlarge : ∀ {α : Type} [Fintype α] [DecidableEq α] {d D : ℕ},
      M ≤ D → D ≤ H * d →
      ∀ A B : ℕ → Finset (Finset α),
      (∀ i ≤ d, 0 < (A i).card * (B i).card) →
      (∑ i ∈ range (d + 1), (A i).card * (B i).card) ≤ d * D →
      ∃ U : (α → Fin 8) → Finset α, H * ∑ f, (U f).card ≤ D * Fintype.card (α → Fin 8) ∧
        ∀ (f : α → Fin 8) (Y : Finset α),
          (∀ x, f x = 0 → x ∈ Y) → U f ⊆ Y →
          ∀ a b : ℕ → Finset α, Monotone a → Monotone b → Disjoint (a d) (b d) →
          (∀ i ≤ d, a i ∈ A i ∧ b i ∈ B i) →
          (∀ i j, i < j → j ≤ d →
            (a j \ a i).card = j - i ∧ (b j \ b i).card = j - i ∧
            (a j \ a i ∩ Y).card + (b j \ b i ∩ Y).card ≤ j - i) → False)
    (hsmall : ∀ {α : Type} [Fintype α] [DecidableEq α] {d D : ℕ},
      n0 ≤ d → 0 < D → D ≤ M →
      ∀ A B : ℕ → Finset (Finset α),
      (∀ i ≤ d, 0 < (A i).card * (B i).card) →
      (∑ i ∈ range (d + 1), (A i).card * (B i).card) ≤ d * D →
      ∃ U : (α → Fin 8) → Finset α, H * ∑ f, (U f).card ≤ D * Fintype.card (α → Fin 8) ∧
        ∀ (f : α → Fin 8) (Y : Finset α),
          (∀ x, f x = 0 → x ∈ Y) → U f ⊆ Y →
          ∀ a b : ℕ → Finset α, Monotone a → Monotone b → Disjoint (a d) (b d) →
          (∀ i ≤ d, a i ∈ A i ∧ b i ∈ B i) →
          (∀ i j, i < j → j ≤ d →
            (a j \ a i).card = j - i ∧ (b j \ b i).card = j - i ∧
            (a j \ a i ∩ Y).card + (b j \ b i ∩ Y).card ≤ j - i) → False)
    {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (hd0 : n0 ≤ d) (hd1 : 1 ≤ d)
    (A B : ℕ → Finset (Finset α))
    (hpos : ∀ i ≤ d, 0 < (A i).card * (B i).card)
    (hcost : (∑ i ∈ range (d + 1), (A i).card * (B i).card) ≤ C * d^2) :
    let S := ∑ i ∈ range (d + 1), (A i).card * (B i).card
    let D := S / d + 1
    ∃ U : (α → Fin 8) → Finset α,
      H * ∑ f, (U f).card ≤ D * Fintype.card (α → Fin 8) ∧
      ∀ (f : α → Fin 8) (Y : Finset α),
        (∀ x, f x = 0 → x ∈ Y) → U f ⊆ Y →
        ∀ a b : ℕ → Finset α, Monotone a → Monotone b → Disjoint (a d) (b d) →
        (∀ i ≤ d, a i ∈ A i ∧ b i ∈ B i) →
        (∀ i j, i < j → j ≤ d →
          (a j \ a i).card = j - i ∧ (b j \ b i).card = j - i ∧
          (a j \ a i ∩ Y).card + (b j \ b i ∩ Y).card ≤ j - i) → False := by
  intro S D
  have hS_le : S ≤ d * D := by
    change S ≤ d * (S / d + 1)
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod S d
    have := Nat.mod_lt S hd1
    omega
  have hDpos : 0 < D := Nat.succ_pos (S / d)
  have hDle : D ≤ H * d := by
    change S / d + 1 ≤ H * d
    have h1 : S ≤ d * (C * d) := by
      calc S ≤ C * d^2 := hcost
      _ = d * (C * d) := by ring
    have h2 : S / d ≤ C * d := Nat.div_le_of_le_mul h1
    nlinarith
  rcases le_total D M with hDM | hMD
  · exact hsmall hd0 hDpos hDM A B hpos hS_le
  · exact hlarge hMD hDle A B hpos hS_le

open Finset in
theorem balanced_chain_product_barrier_exists_le
    {α : Type} [Fintype α] [Nonempty α] (X : α → ℕ) (n K : ℕ) (hK : 0 < K)
    (hsum : K * ∑ a, X a ≤ K * n * Fintype.card α) :
    ∃ a, X a ≤ n := by
  by_contra! h
  have h1 : ∀ a, n + 1 ≤ X a := fun a => h a
  have h2 : (n + 1) * Fintype.card α ≤ ∑ a, X a := by
    calc (n + 1) * Fintype.card α = ∑ _a : α, (n + 1) := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ a, X a := sum_le_sum (fun a _ => h1 a)
  have h3 : K * (n + 1) * Fintype.card α ≤ K * ∑ a, X a := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left K h2
  have h4 : 0 < Fintype.card α := Fintype.card_pos
  nlinarith

open Finset in
set_option maxHeartbeats 2500000 in
theorem balanced_chain_product_barrier (C : ℕ) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ n ≥ d, ∀ {ι : Type} (I : Finset ι)
      (A B : ι → ℕ → Finset (Finset (Fin (2*n)))),
      (∑ t ∈ I, ∑ i ∈ range (d+1), (A t i).card * (B t i).card) ≤ C*d^2 →
      ∃ Y : Finset (Fin (2*n)), Y.card = n ∧
        ¬ ∃ t ∈ I, ∃ a b : ℕ → Finset (Fin (2*n)), Monotone a ∧ Monotone b ∧
          Disjoint (a d) (b d) ∧ (∀ i ≤ d, a i ∈ A t i ∧ b i ∈ B t i) ∧
          ∀ i j, i < j → j ≤ d →
            (a j \ a i).card = j-i ∧ (b j \ b i).card = j-i ∧
            ((a j \ a i) ∩ Y).card + ((b j \ b i) ∩ Y).card ≤ j-i := by
  let H := 8 * C + 1
  obtain ⟨M, _hMpos, hlarge⟩ := balanced_chain_large_trial H
  obtain ⟨n0, hsmall⟩ := balanced_chain_small_trial M H
  use n0 + 1
  intro d hd n hn ι I A B hcost
  have hd0 : n0 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hC : C + 1 ≤ H := by omega
  let α := Fin (2 * n)
  classical
  let S : ι → ℕ := fun t => ∑ i ∈ range (d + 1), (A t i).card * (B t i).card
  let I_pos := I.filter (fun t => ∀ i ≤ d, 0 < (A t i).card * (B t i).card)
  have hS_le_cost : ∀ t ∈ I_pos, S t ≤ C * d^2 := by
    intro t ht
    have htI : t ∈ I := (mem_filter.mp ht).1
    have h1 : S t ≤ ∑ t' ∈ I, S t' :=
      single_le_sum (fun _ _ => Nat.zero_le _) htI
    exact h1.trans hcost
  have hchoose : ∀ t : ι, ∃ U : (α → Fin 8) → Finset α, t ∈ I_pos →
      H * ∑ f, (U f).card ≤ (S t / d + 1) * Fintype.card (α → Fin 8) ∧
      ∀ (f : α → Fin 8) (Y : Finset α),
        (∀ x, f x = 0 → x ∈ Y) → U f ⊆ Y →
        ∀ a b : ℕ → Finset α, Monotone a → Monotone b → Disjoint (a d) (b d) →
        (∀ i ≤ d, a i ∈ A t i ∧ b i ∈ B t i) →
        (∀ i j, i < j → j ≤ d →
          (a j \ a i).card = j - i ∧ (b j \ b i).card = j - i ∧
          (a j \ a i ∩ Y).card + (b j \ b i ∩ Y).card ≤ j - i) → False := by
    intro t
    by_cases ht : t ∈ I_pos
    · have hpos : ∀ i ≤ d, 0 < (A t i).card * (B t i).card := (mem_filter.mp ht).2
      obtain ⟨U, hU⟩ := balanced_chain_product_barrier_trial C H M n0 hC hlarge hsmall
        hd0 hd1 (A t) (B t) hpos (hS_le_cost t ht)
      exact ⟨U, fun _ => hU⟩
    · exact ⟨fun _ => ∅, fun h => (ht h).elim⟩
  choose U hU using hchoose
  let D : ι → ℕ := fun t => S t / d + 1
  have hS_pos : ∀ t ∈ I_pos, d ≤ S t := by
    intro t ht
    have hpos : ∀ i ≤ d, 0 < (A t i).card * (B t i).card := (mem_filter.mp ht).2
    have h1 : ∀ i ∈ range (d + 1), 1 ≤ (A t i).card * (B t i).card := by
      intro i hi
      have : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact hpos i this
    have h2 : ∑ _i ∈ range (d + 1), 1 ≤ ∑ i ∈ range (d + 1), (A t i).card * (B t i).card :=
      sum_le_sum h1
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h2
    change d ≤ ∑ i ∈ range (d + 1), (A t i).card * (B t i).card
    omega
  have hD_sum : ∑ t ∈ I_pos, D t ≤ 2 * C * n := by
    have hsub : I_pos ⊆ I := filter_subset _ _
    have hsum_pos : ∑ t ∈ I_pos, S t ≤ C * d^2 := by
      have : ∑ t ∈ I_pos, S t ≤ ∑ t ∈ I, S t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      exact this.trans hcost
    have h1 : ∀ t ∈ I_pos, d * D t ≤ 2 * S t := by
      intro t ht
      change d * (S t / d + 1) ≤ 2 * S t
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d]
      have := Nat.div_mul_le_self (S t) d
      have := hS_pos t ht
      omega
    have h2 : d * ∑ t ∈ I_pos, D t ≤ 2 * ∑ t ∈ I_pos, S t := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum h1
    have h3 : 2 * ∑ t ∈ I_pos, S t ≤ d * (2 * C * d) := by
      nlinarith [hsum_pos]
    have h4 : ∑ t ∈ I_pos, D t ≤ 2 * C * d :=
      Nat.le_of_mul_le_mul_left (h2.trans h3) (by omega : 0 < d)
    have : 2 * C * d ≤ 2 * C * n := by nlinarith
    exact h4.trans this
  let Z : (α → Fin 8) → Finset α := fun f => univ.filter (fun x => f x = 0)
  let U_sum : (α → Fin 8) → ℕ := fun f => ∑ t ∈ I_pos, (U t f).card
  let sZ := ∑ f : α → Fin 8, (Z f).card
  let sU := ∑ f : α → Fin 8, U_sum f
  have hZ : 4 * sZ = n * Fintype.card (α → Fin 8) := by
    have h := @balanced_chain_random_zeros α _ _
    have hcard : Fintype.card α = 2 * n := Fintype.card_fin (2 * n)
    rw [hcard, mul_assoc] at h
    change 8 * sZ = 2 * (n * Fintype.card (α → Fin 8)) at h
    omega
  have hU_bound : H * sU ≤ 2 * C * n * Fintype.card (α → Fin 8) := by
    calc H * sU = H * ∑ f : α → Fin 8, ∑ t ∈ I_pos, (U t f).card := rfl
    _ = H * ∑ t ∈ I_pos, ∑ f : α → Fin 8, (U t f).card := by rw [sum_comm]
    _ = ∑ t ∈ I_pos, H * ∑ f : α → Fin 8, (U t f).card := by rw [mul_sum]
    _ ≤ ∑ t ∈ I_pos, D t * Fintype.card (α → Fin 8) := sum_le_sum (fun t ht => (hU t ht).1)
    _ = (∑ t ∈ I_pos, D t) * Fintype.card (α → Fin 8) := by rw [sum_mul]
    _ ≤ (2 * C * n) * Fintype.card (α → Fin 8) := Nat.mul_le_mul_right _ hD_sum
    _ = 2 * C * n * Fintype.card (α → Fin 8) := by ring
  have hX_sum : 4 * H * ∑ f : α → Fin 8, ((Z f).card + U_sum f) ≤ 4 * H * n * Fintype.card (α → Fin 8) := by
    rw [sum_add_distrib]
    have h1 : 4 * H * sZ = H * n * Fintype.card (α → Fin 8) := by
      calc 4 * H * sZ = H * (4 * sZ) := by ring
      _ = H * (n * Fintype.card (α → Fin 8)) := by rw [hZ]
      _ = H * n * Fintype.card (α → Fin 8) := by ring
    have h2 : 4 * H * sU ≤ 8 * C * n * Fintype.card (α → Fin 8) := by
      calc 4 * H * sU = 4 * (H * sU) := by ring
      _ ≤ 4 * (2 * C * n * Fintype.card (α → Fin 8)) := Nat.mul_le_mul_left 4 hU_bound
      _ = 8 * C * n * Fintype.card (α → Fin 8) := by ring
    have h3 : 4 * H * (sZ + sU) = 4 * H * sZ + 4 * H * sU := by ring
    rw [h3]
    have h4 : H * n * Fintype.card (α → Fin 8) + 8 * C * n * Fintype.card (α → Fin 8) = (H + 8 * C) * n * Fintype.card (α → Fin 8) := by ring
    have h5 : (H + 8 * C) * n * Fintype.card (α → Fin 8) ≤ 4 * H * n * Fintype.card (α → Fin 8) := by
      dsimp [H]
      nlinarith
    linarith
  have h4Hpos : 0 < 4 * H := by dsimp [H]; omega
  have hex : ∃ f : α → Fin 8, (Z f).card + U_sum f ≤ n :=
    balanced_chain_product_barrier_exists_le (fun f => (Z f).card + U_sum f) n (4 * H) h4Hpos hX_sum
  obtain ⟨f, hf⟩ := hex
  let V := Z f ∪ I_pos.biUnion (fun t => U t f)
  have hV_le : V.card ≤ n := by
    have h1 : V.card ≤ (Z f).card + (I_pos.biUnion (fun t => U t f)).card := card_union_le _ _
    have h2 : (I_pos.biUnion (fun t => U t f)).card ≤ U_sum f := card_biUnion_le
    omega
  have hn_le_card : n ≤ Fintype.card α := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨Y, hVY, hYcard⟩ := Finset.exists_superset_card_eq hV_le hn_le_card
  refine ⟨Y, hYcard, ?_⟩
  rintro ⟨t, ht, a, b, hma, hmb, hdisj, hab, hsteps⟩
  by_cases hpos : ∀ i ≤ d, 0 < (A t i).card * (B t i).card
  · have ht_pos : t ∈ I_pos := mem_filter.mpr ⟨ht, hpos⟩
    have hUt := (hU t ht_pos).2 f Y
    have hZY : ∀ x, f x = 0 → x ∈ Y := by
      intro x hx
      have : x ∈ Z f := mem_filter.mpr ⟨mem_univ x, hx⟩
      exact hVY (mem_union_left _ this)
    have hUY : U t f ⊆ Y := by
      intro x hx
      have : x ∈ I_pos.biUnion (fun t' => U t' f) := mem_biUnion.mpr ⟨t, ht_pos, hx⟩
      exact hVY (mem_union_right _ this)
    exact hUt hZY hUY a b hma hmb hdisj (fun i hi => hab i hi) hsteps
  · push Not at hpos
    rcases hpos with ⟨i, hid, hzero⟩
    have habi := hab i hid
    have hz : (A t i).card * (B t i).card = 0 := Nat.le_zero.mp hzero
    cases Nat.mul_eq_zero.mp hz with
    | inl h1 =>
      have : A t i = ∅ := card_eq_zero.mp h1
      have hmem := habi.1
      rw [this] at hmem
      simp at hmem
    | inr h2 =>
      have : B t i = ∅ := card_eq_zero.mp h2
      have hmem := habi.2
      rw [this] at hmem
      simp at hmem
