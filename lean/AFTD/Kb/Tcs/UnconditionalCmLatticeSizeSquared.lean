import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.Tcs.UnconditionalCmRankBound
import AFTD.Kb.Tcs.LatticeInvolutionSupport

/-!
# unconditional_cm_lattice_size_squared

Topic: combinatorics   Node: 62616dedf619

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Top cycles in the ambient lattice.

For every d≥1, a finite unconditional lattice with the ambient interval homology condition over some field satisfies 9 times 5^(d−1) ≤ (|L|−1)².
-/

open Finset
open scoped Classical

theorem unconditional_cm_lattice_size_squared {d : ℕ} {L : Type*} [Fintype L]
    [Lattice L] [BoundedOrder L] [GradeOrder ℕ L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) (hd : 1 ≤ d)
    {K : Type*} [Field K] {o : L ↪ ℕ} (cm : interval_order_cohen_macaulay K o) :
    9 * 5^(d-1) ≤ (Fintype.card L - 1)^2 := by
  obtain ⟨r,rb,rt,inc⟩ := h.2.2.2 univ
  rw [card_univ,Fintype.card_fin] at rt
  have mono : StrictMono r := fun {a b} ab => (inc a b (subset_univ _) (subset_univ _) ab).1
  obtain ⟨x,_,bx,xt,bd⟩ := unconditional_cm_rank_bound h hd cm r rb rt mono
  let m := max (r x) (d+1-r x)
  let k := m+m-(d+1)
  have mk : m+m = d+1+k := by unfold k m; omega
  let N := Fintype.card L - 1
  have b : 9^m * 5^d ≤ 5^m * 3^d * N := bd
  have sq := Nat.mul_le_mul b b
  have res : 9^d * 9 * 9^k * (5^d * 5^(d-1) * 5) ≤
      (5^d * 5 * 5^k) * 9^d * N^2 := by
    calc
      _ = 9^(m+m) * (5^d * 5^d) := by
        rw [mk,pow_add,pow_succ, mul_assoc (5^d) (5^(d-1)) 5, ← pow_succ (5:ℕ) (d-1),
          Nat.sub_add_cancel hd]
      _ = (9^m * 5^d) * (9^m * 5^d) := by rw [pow_add]; ring
      _ ≤ (5^m * 3^d * N) * (5^m * 3^d * N) := sq
      _ = 5^(m+m) * (3 * 3)^d * N^2 := by rw [pow_add, mul_pow]; ring
      _ = _ := by rw [mk,pow_add,pow_succ]
  have scaled : (5^d * 5 * 5^k * 9^d) * (9 * 5^(d-1)) ≤
      (5^d * 5 * 5^k * 9^d) * N^2 := by
    refine le_trans ?_ res
    calc
      _ ≤ (5^d * 5 * 9^k * 9^d) * (9 * 5^(d-1)) := by gcongr <;> norm_num
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)
