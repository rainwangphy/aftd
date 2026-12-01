import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree

/-!
# matroid_uniform_factorial_residue

Topic: algorithms   Node: c805d61d74c5

Provenance: helper lemma. Uniform seed encoding for raw-query hidden-class coverage on OP-1998.

For 1≤B≤n, reducing a uniformly selected integer below n! modulo B gives every residue equally often. This permits one seed space independent of the hidden number of colors to generate a uniform root bin for every possible B.
-/

theorem matroid_uniform_factorial_residue
    (n B : ℕ) (hB : 1 ≤ B) (hBn : B ≤ n) (r : Fin B) :
    (Finset.univ.filter fun x : Fin (Nat.factorial n) => x.val % B = r.val).card * B = Nat.factorial n := by
  have hBpos : 0 < B := hB
  have hdvd : B ∣ Nat.factorial n := Nat.dvd_factorial hBpos hBn
  have hmul : (Nat.factorial n / B) * B = Nat.factorial n := Nat.div_mul_cancel hdvd
  let s := Finset.univ.filter fun x : Fin (Nat.factorial n) => x.val % B = r.val
  let t : Finset (Fin (Nat.factorial n / B)) := Finset.univ
  have hcard : s.card = t.card := by
    refine Finset.card_bij' (fun x _ => ⟨x.val / B, ?_⟩) (fun q _ => ⟨q.val * B + r.val, ?_⟩) ?_ ?_ ?_ ?_
    · have hx : x.val < B * (Nat.factorial n / B) := by
        calc x.val < Nat.factorial n := x.isLt
        _ = (Nat.factorial n / B) * B := hmul.symm
        _ = B * (Nat.factorial n / B) := mul_comm _ _
      exact Nat.div_lt_of_lt_mul hx
    · have hq : q.val + 1 ≤ Nat.factorial n / B := q.isLt
      have h1 : (q.val + 1) * B ≤ (Nat.factorial n / B) * B := Nat.mul_le_mul_right B hq
      have h2 : q.val * B + r.val < (q.val + 1) * B := by
        rw [add_mul, one_mul]
        exact Nat.add_lt_add_left r.isLt (q.val * B)
      omega
    · intro a ha
      exact Finset.mem_univ _
    · intro q hq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · intro a ha
      rw [Finset.mem_filter] at ha
      ext
      dsimp
      have hr : r.val = a.val % B := ha.2.symm
      rw [hr, Nat.div_add_mod' a.val B]
    · intro q hq
      ext
      dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  rw [hcard]
  rw [Finset.card_univ, Fintype.card_fin]
  exact hmul
