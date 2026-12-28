import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSampleChanges
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_sample_count

Topic: combinatorics   Node: 9bd12738d04a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

In a sign table of length n with r ≥ 2 colors, suppose that each row passes its own residue test and fails at least a tests. If no column alternates from failure for d+2 terms, then 2ma+a+r ≤ r(d+2) whenever m(r−1)<n.
-/

set_option maxHeartbeats 1600000

/-- In a sign table of length n with r ≥ 2 colors, suppose that each row passes its own residue test and fails at least a tests. If no column alternates from failure for d+2 terms, then 2ma+a+r ≤ r(d+2) whenever m(r−1)<n. -/
theorem alternating_tverberg_sample_count {d n r m : ℕ} (hr : 2 ≤ r)
    (hm : m*(r-1) < n) (P : Fin n → Fin r → Prop)
    (good : ∀ (k : Fin n) (i : Fin r), k.val%r = i.val → P k i)
    (var : ∀ i, ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) i ↔ j.val%2 = 1)
    (a : ℕ) (miss : ∀ k, ∃ S : Finset (Fin r), S.card = a ∧ ∀ i ∈ S, ¬ P k i) :
    2 * (m*a) + a + r ≤ r * (d+2) := by
  classical
  let u : Fin (m+1) → Fin n := fun b =>
    ⟨b.val*(r-1),lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ b.isLt)) hm⟩
  have hu : StrictMono u := by
    intro i j hij
    exact Fin.lt_def.mpr (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hij) (by omega))
  let last := u (Fin.last m)
  let Z (i : Fin r) := Finset.univ.filter (fun b => ¬ P (u b) i)
  have col (i : Fin r) : 2*(Z i).card + (if P last i then 1 else 0) ≤ d+2 := by
    have ex (b : Fin (m+1)) :
        ∃ v : Fin n, b ≠ Fin.last m → u b ≤ v ∧ P v i ∧ ∀ z, b < z → v ≤ u z := by
      by_cases hb : b = Fin.last m
      · exact ⟨u b,fun h => (h hb).elim⟩
      let A := (u b).val
      let off := if A%r ≤ i.val then i.val - A%r else r+i.val-A%r
      have ho : off < r := by
        have := Nat.mod_lt A (show 0 < r by omega)
        unfold off
        split <;> omega
      have le (z : Fin (m+1)) (hz : b < z) : A + off ≤ (u z).val := by
        have h := Nat.mul_le_mul_right (r-1) (show b.val+1 ≤ z.val from hz)
        rw [Nat.succ_mul] at h
        change b.val*(r-1)+off ≤ z.val*(r-1)
        omega
      have hv := (le (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) hb)).trans_lt (u _).isLt
      refine ⟨⟨A+off,hv⟩,fun _ => ⟨Nat.le_add_right _ _,good _ _ ?_,fun z hz => le z hz⟩⟩
      change (A+off)%r = i.val
      rw [Nat.add_mod, Nat.mod_eq_of_lt ho]
      unfold off
      split
      · rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt i.isLt]
      · rw [Nat.add_sub_of_le (by have := Nat.mod_lt A (show 0 < r by omega); omega),
          Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    choose v hv using ex
    apply alternating_tverberg_sample_changes (fun k => P k i) u v hu hv (var i) _
      (fun b hb => (Finset.mem_filter.mp hb).2) _ (by split <;> omega)
    intro h
    change P last i
    split at h
    · assumption
    · omega
  let num (b : Fin (m+1)) := (Finset.univ.filter fun i => ¬ P (u b) i).card
  have low (b) : a ≤ num b := by
    obtain ⟨S,hS,h⟩ := miss (u b)
    rw [← hS]
    exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i hi⟩
  have eq : ∑ i, (Z i).card = ∑ b, num b := by
    calc
      _ = ∑ i : Fin r, ∑ b : Fin (m+1), if ¬ P (u b) i then (1 : ℕ) else 0 := by
        simp only [Z, Finset.sum_boole, Nat.cast_id]
      _ = _ := by rw [Finset.sum_comm]; simp only [num, Finset.sum_boole, Nat.cast_id]
  have init : m*a ≤ ∑ j : Fin m, num j.castSucc := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin m) _ => low j.castSucc)
  have hl : (Finset.univ.filter fun i => P last i).card + num (Fin.last m) = r := by
    simpa only [Fintype.card_fin,Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => P last i)
  have hlast := low (Fin.last m)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => col i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, eq, Fin.sum_univ_castSucc] at total
  simp only [Finset.sum_boole, Nat.cast_id, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at total
  omega
