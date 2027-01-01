import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitRankTransferMany
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# borda_rank_sums_of_majorization

Topic: social_choice   Node: 1d184a89be11

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. General score realization without a unit restriction. The source proves a characterization of rankings. For comparison, arXiv:1105.5667 uses the two-permutation sum problem. Fin n is zero based, so these are points awarded for opponents below.

Let k be at least three. For any n let s be a vector of natural numbers indexed by Fin n with total k times the sum of ranks 0 through n−1. Suppose every subset A of indices satisfies twice the sum of s over A at least k times the cardinality of A times one less than that cardinality. Then s is the coordinatewise sum of k permutations of the zero-based ranks on Fin n.
-/

open Finset

theorem borda_rank_sums_of_majorization (n k : ℕ) (hk : 3 ≤ k) (s : Fin n → ℕ)
    (total : (∑ i, s i) = k * (∑ i : Fin n, i.val))
    (lower : ∀ A : Finset (Fin n), k * A.card * (A.card - 1) ≤ 2 * (∑ i ∈ A, s i))
    :
    ∃ P : Fin k → Equiv.Perm (Fin n), ∀ i, (∑ v, (P v i).val) = s i := by
  classical
  let r := (Tuple.sort s).symm
  let A (j : Fin n) := univ.filter fun i => r i ≤ r j
  let T (P : Fin k → Equiv.Perm (Fin n)) (i : Fin n) := ∑ v, (P v i).val
  let good (P : Fin k → Equiv.Perm (Fin n)) :=
    ∀ j, (∑ i ∈ A j, T P i) ≤ ∑ i ∈ A j, s i
  let excess (P : Fin k → Equiv.Perm (Fin n)) := ∑ i, (T P i - s i)
  have mem (i j) : i ∈ A j ↔ r i ≤ r j := by simp [A]
  -- Identical rankings attain the lower bounds on the sorted prefixes.
  have init : good (fun _ => r) := by
    intro j
    have im : (A j).image (fun i => (r i).val) = range ((r j).val + 1) := by
      ext k
      rw [mem_image, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact Nat.lt_succ_of_le ((mem i j).mp hi)
      · intro hk
        let u : Fin n := ⟨k, by omega⟩
        refine ⟨r.symm u, ?_, ?_⟩
        · rw [mem, Equiv.apply_symm_apply]
          exact Nat.le_of_lt_succ hk
        · rw [Equiv.apply_symm_apply]
    have inj : Set.InjOn (fun i => (r i).val) ↑(A j) :=
      fun _ _ _ _ h => r.injective (Fin.ext h)
    have size := card_image_of_injOn inj
    rw [im, card_range] at size
    have sm : (∑ i ∈ A j, (r i).val) = ∑ k ∈ range ((r j).val + 1), k := by
      rw [← sum_image (f := fun k : ℕ => k) (g := fun i => (r i).val) inj, im]
    have h := lower (A j)
    rw [← size, mul_assoc, ← sum_range_id_mul_two, ← mul_assoc] at h
    simp only [T, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, sm]
    omega
  let F := univ.filter good
  obtain ⟨P, hP, best⟩ := exists_min_image F excess
    ⟨fun _ => r, mem_filter.mpr ⟨mem_univ _, init⟩⟩
  have ok : good P := (mem_filter.mp hP).2
  have no : ∀ i, T P i ≤ s i := by
    by_contra! bad
    -- The first excess in sorted order must be preceded by a shortage.
    let X := univ.filter fun i => s i < T P i
    have ne : X.Nonempty := by
      obtain ⟨i, hi⟩ := bad
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    obtain ⟨x, hx, first⟩ := exists_min_image X r ne
    have high : s x < T P x := (mem_filter.mp hx).2
    have shortage : ∃ y ∈ A x, T P y < s y := by
      by_contra! full
      exact (ok x).not_gt (sum_lt_sum full ⟨x, (mem x x).mpr le_rfl, high⟩)
    obtain ⟨y, hy, low⟩ := shortage
    have xy : x ≠ y := by
      intro e
      subst y
      omega
    have order : s y ≤ s x := by
      have h := Tuple.monotone_sort s ((mem y x).mp hy)
      simpa only [Function.comp_apply, r, Equiv.apply_symm_apply] using h
    obtain ⟨Q, move⟩ := unit_rank_transfer_many n k hk P x y (low.trans_le order |>.trans high)
    change ∀ i, T Q i + (if i = x then 1 else 0) =
      T P i + (if i = y then 1 else 0) at move
    have goodQ : good Q := by
      intro j
      have shift := sum_congr (s₁ := A j) rfl (fun i _ => move i)
      simp only [sum_add_distrib, sum_ite_eq'] at shift
      have h := ok j
      by_cases xin : x ∈ A j
      · rw [if_pos xin] at shift
        split_ifs at shift <;> omega
      rw [if_neg xin] at shift
      by_cases yin : y ∈ A j
      · rw [if_pos yin] at shift
        have le (i) (hi : i ∈ A j) : T P i ≤ s i := by
          by_contra! gt
          have hxi := first i (mem_filter.mpr ⟨mem_univ _, gt⟩)
          exact xin ((mem x j).mpr (hxi.trans ((mem i j).mp hi)))
        have strict := sum_lt_sum le ⟨y, yin, low⟩
        omega
      rw [if_neg yin] at shift
      omega
    have improve : excess Q < excess P := by
      refine sum_lt_sum ?_ ⟨x, mem_univ _, ?_⟩
      · intro i _
        have h := move i
        by_cases e : i = y
        · subst i
          rw [if_pos rfl] at h
          split_ifs at h <;> omega
        rw [if_neg e] at h
        split_ifs at h <;> omega
      · have h := move x
        rw [if_pos rfl, if_neg xy] at h
        omega
    exact (best Q (mem_filter.mpr ⟨mem_univ _, goodQ⟩)).not_gt improve
  have all : (∑ i, T P i) = ∑ i, s i := by
    have per (v : Fin k) : (∑ i, (P v i).val) = ∑ i : Fin n, i.val :=
      Equiv.sum_comp (P v) Fin.val
    unfold T
    rw [sum_comm, total]
    simp only [per, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨P, fun i => (no i).eq_of_not_lt ?_⟩
  intro strict
  exact all.not_lt (sum_lt_sum (fun j _ => no j) ⟨i, mem_univ _, strict⟩)
