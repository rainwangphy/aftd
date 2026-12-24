import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingStep
import AFTD.Kb.GameTheoryEconomics.DoublingKOdd

/-!
# doubling_k_odd_step

Topic: combinatorial_games   Node: 1d90b3805dee

Provenance: formalization of a published result. Source: arXiv:2612.34504 Invariant 2 -- Fair balancing of numbers under the doubling rule

Let k be a natural number, d : Fin k → ℕ a function, and i, j : Fin k distinct indices with d j ≤ d i. If both d i and d j are odd, then doubling_k_odd (doubling_step d i j) = doubling_k_odd d - 2. If not both d i and d j are odd, then doubling_k_odd (doubling_step d i j) = doubling_k_odd d. In particular, doubling_k_odd (doubling_step d i j) ≤ doubling_k_odd d.
-/

lemma doubling_k_odd_step_card_filter_insert {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (a : α) (s : Finset α) (ha : a ∉ s) :
    (Finset.filter p (insert a s)).card = (if p a then 1 else 0) + (Finset.filter p s).card := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    · omega
    · intro hmem
      rw [Finset.mem_filter] at hmem
      exact ha hmem.1
  · omega

lemma doubling_k_odd_step_decomp {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) :
    doubling_k_odd d =
    (if Odd (d i) then 1 else 0) + (if Odd (d j) then 1 else 0) +
    (Finset.filter (fun m => Odd (d m)) ((Finset.univ.erase i).erase j)).card := by
  have huniv : (Finset.univ : Finset (Fin k)) = insert i (insert j ((Finset.univ.erase i).erase j)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    tauto
  change (Finset.filter (fun m => Odd (d m)) Finset.univ).card = _
  nth_rw 1 [huniv]
  have hj : j ∉ (Finset.univ.erase i).erase j := by simp
  have hi : i ∉ insert j ((Finset.univ.erase i).erase j) := by simp [hij]
  have h1 := doubling_k_odd_step_card_filter_insert (fun m => Odd (d m)) i (insert j ((Finset.univ.erase i).erase j)) hi
  have h2 := doubling_k_odd_step_card_filter_insert (fun m => Odd (d m)) j ((Finset.univ.erase i).erase j) hj
  omega

/-- Under a doubling move, k_odd drops by 2 if both fields were odd, remains unchanged otherwise, and never increases. -/
theorem doubling_k_odd_step {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) (hle : d j ≤ d i) : (Odd (d i) ∧ Odd (d j) → doubling_k_odd (doubling_step d i j) = doubling_k_odd d - 2) ∧ (¬ (Odd (d i) ∧ Odd (d j)) → doubling_k_odd (doubling_step d i j) = doubling_k_odd d) ∧ doubling_k_odd (doubling_step d i j) ≤ doubling_k_odd d := by
  set s := (Finset.univ.erase i).erase j
  have hstep_i : doubling_step d i j i = d i - d j := by
    unfold doubling_step; simp
  have hstep_j : doubling_step d i j j = 2 * d j := by
    unfold doubling_step; simp [hij.symm]
  have hfilter : Finset.filter (fun m => Odd (doubling_step d i j m)) s =
      Finset.filter (fun m => Odd (d m)) s := by
    apply Finset.filter_congr
    intro m hm
    rw [Finset.mem_erase, Finset.mem_erase] at hm
    unfold doubling_step
    simp [hm.1, hm.2.1]
  have hodd_2dj : ¬ Odd (2 * d j) := by
    rw [Nat.not_odd_iff_even]
    exact even_two_mul (d j)
  have hd : doubling_k_odd d =
      (if Odd (d i) then 1 else 0) + (if Odd (d j) then 1 else 0) + (Finset.filter (fun m => Odd (d m)) s).card :=
    doubling_k_odd_step_decomp d i j hij
  have hd' : doubling_k_odd (doubling_step d i j) =
      (if Odd (d i - d j) then 1 else 0) +
      (Finset.filter (fun m => Odd (d m)) s).card := by
    have h := doubling_k_odd_step_decomp (doubling_step d i j) i j hij
    rw [hstep_i, hstep_j, hfilter] at h
    simp [hodd_2dj] at h
    exact h
  have hparity : Odd (d i - d j) ↔ (Odd (d i) ↔ ¬ Odd (d j)) := by
    rw [Nat.odd_sub hle, ← Nat.not_odd_iff_even]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hi, hj⟩
    have hsub : ¬ Odd (d i - d j) := by
      rw [hparity]
      simp [hi, hj]
    simp [hd, hd', hi, hj, hsub]
  · intro hnot
    by_cases hi : Odd (d i) <;> by_cases hj : Odd (d j)
    · exfalso; exact hnot ⟨hi, hj⟩
    · have hsub : Odd (d i - d j) := by
        rw [hparity]
        simp [hi, hj]
      simp [hd, hd', hi, hj, hsub]
    · have hsub : Odd (d i - d j) := by
        rw [hparity]
        simp [hi, hj]
      simp [hd, hd', hi, hj, hsub]
    · have hsub : ¬ Odd (d i - d j) := by
        rw [hparity]
        simp [hi, hj]
      simp [hd, hd', hi, hj, hsub]
  · by_cases h : Odd (d i) ∧ Odd (d j)
    · have hsub : ¬ Odd (d i - d j) := by
        rw [hparity]
        simp [h.1, h.2]
      simp [hd, hd', h.1, h.2, hsub]
    · by_cases hi : Odd (d i) <;> by_cases hj : Odd (d j)
      · exfalso; exact h ⟨hi, hj⟩
      · have hsub : Odd (d i - d j) := by
          rw [hparity]
          simp [hi, hj]
        simp [hd, hd', hi, hj, hsub]
      · have hsub : Odd (d i - d j) := by
          rw [hparity]
          simp [hi, hj]
        simp [hd, hd', hi, hj, hsub]
      · have hsub : ¬ Odd (d i - d j) := by
          rw [hparity]
          simp [hi, hj]
        simp [hd, hd', hi, hj, hsub]
