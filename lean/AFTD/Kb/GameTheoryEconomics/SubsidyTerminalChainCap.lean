import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# subsidy_terminal_chain_cap

Topic: fair_division   Node: e6b7a9443bfa

Provenance: original. Related work: OP-4525, IN-3117. Sharpness of using distinct recipient bundles for the two final goods in subsidy_two_token_extension. Experiments 85113 and 85115.

Let n be a natural number. Suppose a is a nonnegative real function on Fin (n+1) and k and B are real numbers with the sum of all a(i) at most k. Set v(i,j) equal to k if i=j, to k+a(j) if i<j, and to a(j) otherwise. There is a permutation π of Fin (n+1) and a real function p on that set with 0≤p(i)≤B for every i and v(i,π(j))+p(j)≤v(i,π(i))+p(i) for all i,j if and only if the sum of all a(i) minus a(0) is at most B.
-/

set_option maxHeartbeats 700000

theorem subsidy_terminal_chain_cap {n : ℕ} (a : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (k B : ℝ) (hk : (∑ i, a i) ≤ k) :
    let v := fun i j : Fin (n+1) => if i = j then k else if i < j then k + a j else a j
    (∃ (π : Equiv.Perm (Fin (n+1))) (p : Fin (n+1) → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ B) ∧
      ∀ i j, v i (π j) + p j ≤ v i (π i) + p i) ↔
      (∑ i, a i) - a 0 ≤ B := by
  classical
  intro v
  let q := fun i => ∑ j ∈ Finset.Ioi i, a j
  have qp (i) : 0 ≤ q i := Finset.sum_nonneg fun j _ => ha j
  have iq (j : Fin (n+1)) : a j + q j = ∑ i ∈ insert j (Finset.Ioi j), a i :=
    (Finset.sum_insert (show j ∉ Finset.Ioi j by simp)).symm
  have price (i j : Fin (n+1)) : v i j + q j ≤ k + q i := by
    by_cases h : i = j
    · simp [v,h]
    by_cases e : i < j
    · have sub : insert j (Finset.Ioi j) ⊆ Finset.Ioi i :=
        Finset.insert_subset (Finset.mem_Ioi.mpr e) (fun _ he =>
          Finset.mem_Ioi.mpr (e.trans (Finset.mem_Ioi.mp he)))
      have le : a j + q j ≤ q i := (iq j).le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg sub fun u _ _ => ha u)
      simpa [v,h,e,add_assoc] using add_le_add_right le k
    · have sub : insert j (Finset.Ioi j) ⊆ Finset.univ := Finset.subset_univ _
      have le : a j + q j ≤ ∑ u, a u := (iq j).le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg sub fun u _ _ => ha u)
      simp only [v,h,e,if_false]
      linarith only [le,hk,qp i]
  constructor
  · intro h
    let d : Fin (n+1) → Fin (n+1) := Fin.lastCases (Fin.last n) Fin.succ
    have hd (r : Fin (n+1) → ℝ) : (∑ i, r (d i)) + r 0 =
        (∑ i, r i) + r (Fin.last n) := by
      rw [Fin.sum_univ_castSucc (fun i => r (d i)), Fin.sum_univ_succ r]
      simp only [d,Fin.lastCases_castSucc,Fin.lastCases_last]
      ring
    obtain ⟨π,hπ⟩ := (subsidy_iff_duplicate_welfare v B).mp h 0 (Fin.last n) d hd
    have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => price i (π i)
    simp only [Finset.sum_add_distrib,Equiv.sum_comp π q] at hu
    have he (i : Fin n) : v i.castSucc (d i.castSucc) = k + a i.succ := by
      have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
      simp [v,d,lt,lt.ne]
    have hh : v (Fin.last n) (d (Fin.last n)) = k := by simp [v,d]
    rw [Fin.sum_univ_castSucc (fun i => v i (d i)),hh] at hπ
    simp only [he,Finset.sum_add_distrib] at hπ
    rw [Fin.sum_univ_castSucc (fun _ : Fin (n+1) => k)] at hu
    rw [Fin.sum_univ_succ a]
    linarith only [hπ,hu]
  · intro h
    refine ⟨Equiv.refl _, q, fun i => ⟨qp i,?_⟩, fun i j => ?_⟩
    · have sub : insert 0 (Finset.Ioi i) ⊆ Finset.univ := Finset.subset_univ _
      have he : (0 : Fin (n+1)) ∉ Finset.Ioi i :=
        fun h0 => not_lt.mpr (Fin.zero_le i) (Finset.mem_Ioi.mp h0)
      have le := Finset.sum_le_sum_of_subset_of_nonneg (f := a) sub fun u _ _ => ha u
      rw [Finset.sum_insert he] at le
      change a 0 + q i ≤ ∑ u, a u at le
      linarith only [h,le]
    · simpa [v] using price i j
