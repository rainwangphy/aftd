import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSampleChanges
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_endpoint_count

Topic: combinatorics   Node: 86babb38267a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Suppose n rows each pass the test of their index modulo r and fail at least a tests. Assume there is no alternation of length d+2 starting with failure, and no such alternation of length d+1 for tests passed in the initial row. Then 2ma ≤ rd whenever m(r−1)<n, for r ≥ 2 and d ≥ 1.
-/

set_option maxHeartbeats 1600000

/-- Suppose n rows each pass the test of their index modulo r and fail at least a tests. Assume there is no alternation of length d+2 starting with failure, and no such alternation of length d+1 for tests passed in the initial row. Then 2ma ≤ rd whenever m(r−1)<n, for r ≥ 2 and d ≥ 1. -/
theorem alternating_tverberg_endpoint_count {d n r m : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hm : m*(r-1) < n) (P : Fin n → Fin r → Prop)
    (good : ∀ (k : Fin n) (i : Fin r), k.val%r = i.val → P k i)
    (var : ∀ i, ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) i ↔ j.val%2 = 1)
    (start : ∀ i, P ⟨0,by omega⟩ i →
      ¬ ∃ f : Fin (d-1+2) ↪o Fin n, ∀ j, P (f j) i ↔ j.val%2 = 1)
    (a : ℕ) (miss : ∀ k, ∃ S : Finset (Fin r), S.card = a ∧ ∀ i ∈ S, ¬ P k i) :
    2 * (m*a) ≤ r*d := by
  cases m with
  | zero => simp
  | succ t =>
    classical
    let u : Fin ((t+1)+1) → Fin n := fun b =>
      ⟨b.val*(r-1),lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ b.isLt)) hm⟩
    have hu : StrictMono u := by
      intro i j hij
      exact Fin.lt_def.mpr (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hij) (by omega))
    let first := u 0
    let last := u (Fin.last (t+1))
    let Z (i : Fin r) := Finset.univ.filter (fun b => ¬ P (u b) i)
    have col (i : Fin r) : 2*(Z i).card + (if P last i then 1 else 0) +
        (if P first i then 1 else 0) ≤ d+2 := by
      have ex (b : Fin ((t+1)+1)) :
          ∃ v : Fin n, b ≠ Fin.last (t+1) → u b ≤ v ∧ P v i ∧ ∀ z, b < z → v ≤ u z := by
        by_cases hb : b = Fin.last (t+1)
        · exact ⟨u b,fun h => (h hb).elim⟩
        let A := (u b).val
        let off := if A%r ≤ i.val then i.val - A%r else r+i.val-A%r
        have ho : off < r := by
          have := Nat.mod_lt A (show 0 < r by omega)
          unfold off
          split <;> omega
        have le (z : Fin ((t+1)+1)) (hz : b < z) : A + off ≤ (u z).val := by
          have h := Nat.mul_le_mul_right (r-1) (show b.val+1 ≤ z.val from hz)
          rw [Nat.succ_mul] at h
          change b.val*(r-1)+off ≤ z.val*(r-1)
          omega
        have hv := (le (Fin.last (t+1)) (lt_of_le_of_ne (Fin.le_last _) hb)).trans_lt (u _).isLt
        refine ⟨⟨A+off,hv⟩,fun _ => ⟨Nat.le_add_right _ _,good _ _ ?_,fun z hz => le z hz⟩⟩
        change (A+off)%r = i.val
        rw [Nat.add_mod, Nat.mod_eq_of_lt ho]
        unfold off
        split
        · rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt i.isLt]
        · rw [Nat.add_sub_of_le (by have := Nat.mod_lt A (show 0 < r by omega); omega),
            Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      choose v hv using ex
      let δ := if P last i then 1 else 0
      have hδ : δ ≤ 1 := by unfold δ; split <;> omega
      have he : δ = 1 → P (u (Fin.last (t+1))) i := by
        unfold δ
        split
        · exact fun _ => ‹P last i›
        · omega
      have hz (b) (hb : b ∈ Z i) : ¬ P (u b) i := (Finset.mem_filter.mp hb).2
      by_cases h : P first i
      · rw [if_pos h]
        have H := alternating_tverberg_sample_changes (fun k => P k i) u v hu hv
          (start i (by have hx : first = ⟨0,by omega⟩ := Fin.ext (Nat.zero_mul _); rwa [← hx])) _ hz δ hδ he
        unfold δ at H
        omega
      · rw [if_neg h,add_zero]
        exact alternating_tverberg_sample_changes (fun k => P k i) u v hu hv
          (var i) _ hz δ hδ he
    let num (b : Fin ((t+1)+1)) := (Finset.univ.filter fun i => ¬ P (u b) i).card
    have low (b) : a ≤ num b := by
      obtain ⟨S,hS,h⟩ := miss (u b)
      rw [← hS]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i hi⟩
    have eq : ∑ i, (Z i).card = ∑ b, num b := by
      calc
        _ = ∑ i : Fin r, ∑ b : Fin ((t+1)+1), if ¬ P (u b) i then (1 : ℕ) else 0 := by
          simp only [Z, Finset.sum_boole, Nat.cast_id]
        _ = _ := by rw [Finset.sum_comm]; simp only [num, Finset.sum_boole, Nat.cast_id]
    have mid : t*a ≤ ∑ j : Fin t, num j.succ.castSucc := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin t) _ => low j.succ.castSucc)
    have hf : (Finset.univ.filter fun i => P first i).card + num 0 = r := by
      simpa only [Fintype.card_fin,Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => P first i)
    have hl : (Finset.univ.filter fun i => P last i).card + num (Fin.last (t+1)) = r := by
      simpa only [Fintype.card_fin,Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => P last i)
    have hfirst := low 0
    have hlast := low (Fin.last (t+1))
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => col i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, eq,
      Fin.sum_univ_castSucc, Fin.sum_univ_succ] at total
    simp only [Finset.sum_boole, Nat.cast_id, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at total
    rw [Nat.mul_add r d 2,Nat.mul_two] at total
    rw [Nat.succ_mul t a]
    rw [show Fin.castSucc (0 : Fin (t+1)) = 0 from Fin.ext rfl] at total
    omega
