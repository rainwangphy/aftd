import AFTD.Prelude

/-!
# alternating_tverberg_periodic_marks

Topic: combinatorics   Node: 7a26a545d2ee

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

On a cycle of n positions suppose every s consecutive positions include a mark and s times the number of marks is at most n. Equality holds and the forward distances from any mark to marks are exactly multiples of s.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- On a cycle of n positions suppose every s consecutive positions include a mark and s times the number of marks is at most n. Equality holds and the forward distances from any mark to marks are exactly multiples of s. -/
theorem alternating_tverberg_periodic_marks {n s : ℕ} [NeZero n] (hs : 0 < s)
    (S : Finset (Fin n)) (hsize : s*S.card ≤ n)
    (hhit : ∀ j : Fin n, ∃ a : ℕ, 0 < a ∧ a ≤ s ∧ j + a ∈ S) :
    s*S.card = n ∧
    ∀ j : Fin n, j ∈ S → ∀ t : ℕ, j + t ∈ S ↔ s ∣ t := by
  classical
  let H (j : Fin n) := (Finset.range s).filter fun a : ℕ => j + (a:Fin n) ∈ S
  have ge (j : Fin n) : 1 ≤ (H j).card := by
    obtain ⟨a,ha,hb,h⟩ := hhit (j-1)
    refine Finset.card_pos.mpr ⟨a-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    have eq : (a:Fin n) = ↑(a-1)+1 := by
      rw [← Nat.cast_one (R := Fin n),← Nat.cast_add,Nat.sub_add_cancel ha]
    rw [eq,← add_assoc,sub_add_eq_add_sub,sub_add_cancel] at h
    exact h
  have total : ∑ j : Fin n, (H j).card = s*S.card := by
    calc
      _ = ∑ j : Fin n, ∑ a ∈ Finset.range s, if j+↑a ∈ S then 1 else 0 := by
        simp only [H,Finset.sum_boole,Nat.cast_id]
      _ = ∑ _ ∈ Finset.range s, S.card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        have eq := Equiv.sum_comp (Equiv.addRight (a:Fin n))
          (fun x => if x ∈ S then (1:ℕ) else 0)
        exact eq.trans (by simp)
      _ = _ := by simp
  have eq : s*S.card = n := hsize.antisymm (by
    rw [← total]; simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => ge j))
  have small (j : Fin n) (hj : j ∈ S) (a : ℕ) (ha : a < s)
      (h : j + a ∈ S) : a = 0 := by
    have cc : (H j).card = 1 := by
      by_contra ne
      have lt : ∑ _j : Fin n, (1:ℕ) < ∑ j : Fin n, (H j).card :=
        Finset.sum_lt_sum (fun i _ => ge i)
          ⟨j,Finset.mem_univ _,(ge j).lt_of_ne (Ne.symm ne)⟩
      rw [total,eq] at lt
      simp at lt
    have zero : (0:ℕ) ∈ H j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs,by simpa using hj⟩
    have aa : a ∈ H j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,h⟩
    exact Finset.card_le_one_iff.mp cc.le aa zero
  have nxt (j : Fin n) (hj : j ∈ S) : j + s ∈ S := by
    obtain ⟨a,ha,hb,h⟩ := hhit j
    by_cases e : a = s
    · rwa [← e]
    exact False.elim (ha.ne' (small j hj a (by omega) h))
  refine ⟨eq,fun j hj t => ?_⟩
  have all (k : ℕ) : j + ↑(s*k) ∈ S := by
    induction k with
    | zero => simpa using hj
    | succ k ih => rw [Nat.mul_succ,Nat.cast_add,← add_assoc]; exact nxt _ ih
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    apply small _ (all (t/s)) _ (Nat.mod_lt _ hs)
    rw [add_assoc,← Nat.cast_add,Nat.div_add_mod]
    exact h
  · rintro ⟨k,rfl⟩
    exact all k
