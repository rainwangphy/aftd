import AFTD.Prelude

/-!
# balanced_chain_separator_grid

Topic: combinatorics   Node: 4e0ca381bd1d

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

For natural Q, D = 2Q + 6, K = D(Q+1)+1 and positive natural s, there is a strictly increasing map f on the naturals with f(x) ≤ 2x. Whenever j ≤ Q and y−x ≥ sK^(j+1) with y ≥ x, some consecutive f-values from x to y enclose at least DsK^j integers strictly between them.
-/

open Finset in

theorem balanced_chain_separator_grid (Q D K : ℕ) (hD : D = 2*Q+6)
    (hK : K = D*(Q+1)+1) (s : ℕ) (hs : 0 < s) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ x, f x ≤ 2*x) ∧
      ∀ (j x y : ℕ), j ≤ Q → x + s*K^(j+1) ≤ y →
        ∃ z, x < z ∧ z ≤ y ∧ f (z-1) + 1 + D*(s*K^j) ≤ f z := by
  have hk : 0 < K := by rw [hK, hD]; exact Nat.succ_pos _
  let term (x i : ℕ) := x / (s*K^(i+1)) * (s*K^i)
  let gap (x : ℕ) := ∑ i ∈ range (Q+1), term x i
  have monoTerm {x y : ℕ} (hxy : x ≤ y) (i : ℕ) : term x i ≤ term y i :=
    Nat.mul_le_mul_right _ (Nat.div_le_div_right hxy)
  refine ⟨fun x => x + D * gap x, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Nat.add_lt_add_of_lt_of_le hxy (Nat.mul_le_mul_left D
      (sum_le_sum fun i _ => monoTerm hxy.le i))
  · intro x
    have bound : gap x * K ≤ (Q+1)*x := by
      unfold gap
      rw [sum_mul]
      calc
        _ ≤ ∑ _i ∈ range (Q+1), x := by
          refine sum_le_sum fun i _ => ?_
          unfold term
          rw [Nat.mul_assoc, Nat.mul_assoc s, ← pow_succ]
          exact Nat.div_mul_le_self _ _
        _ = _ := by simp
    have fit : D * gap x ≤ x := by
      refine Nat.le_of_mul_le_mul_right ?_ hk
      calc
        _ = D * (gap x * K) := Nat.mul_assoc _ _ _
        _ ≤ D * ((Q+1)*x) := Nat.mul_le_mul_left D bound
        _ = x * (D*(Q+1)) := by ring
        _ ≤ x * K := Nat.mul_le_mul_left x (by omega)
    exact (Nat.add_le_add_left fit x).trans_eq (two_mul x).symm
  · intro j x y hj hxy
    let M := s*K^(j+1)
    have hm : 0 < M := Nat.mul_pos hs (pow_pos hk _)
    let q := x/M+1
    let z := q*M
    have hx : x < z := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (x/M))
    have hy : z ≤ y := by
      change (x/M+1)*M ≤ y
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (Nat.div_mul_le_self x M) M).trans hxy
    have hq : (z-1)/M < q :=
      (Nat.div_lt_iff_lt_mul hm).mpr (show z-1 < z by omega)
    have inc : term (z-1) j + s*K^j ≤ term z j := by
      change (z-1)/M*(s*K^j) + s*K^j ≤ z/M*(s*K^j)
      have hz : z/M = q := Nat.mul_div_cancel q hm
      rw [← Nat.succ_mul, hz]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
    have jump : gap (z-1) + s*K^j ≤ gap z := by
      have hj' : j ∈ range (Q+1) := mem_range.mpr (by omega)
      unfold gap
      rw [← add_sum_erase _ (term (z-1)) hj', ← add_sum_erase _ (term z) hj',
        Nat.add_right_comm]
      exact Nat.add_le_add inc (sum_le_sum fun i _ => monoTerm (Nat.sub_le z 1) i)
    refine ⟨z, hx, hy, ?_⟩
    have paid := Nat.mul_le_mul_left D jump
    rw [Nat.mul_add] at paid
    change z-1 + D*gap (z-1) + 1 + D*(s*K^j) ≤ z + D*gap z
    omega
