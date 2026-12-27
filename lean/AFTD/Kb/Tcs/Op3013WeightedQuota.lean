import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement

/-!
# op_3013_weighted_quota

Topic: automata   Node: 992397a8689f

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Weighted form of the square-root allocation in op_3013_cubic_suffix_agreement.

For M positive and m the integer binary logarithm of M, multiplying each consecutive window quota at i<M by 1+m−⌊log₂(i+1)⌋ still gives total cost at most 1000M.
-/

namespace GateWidth.Color

private lemma prefixQuota (M k : ℕ) :
    (∑ i ∈ Finset.range k, quota M i) = 4*(Nat.sqrt (M*k)+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have inc := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left M (Nat.le_succ k))
    change Nat.sqrt (M*k) ≤ Nat.sqrt (M*(k+1)) at inc
    rw [Finset.sum_range_succ,ih,quota]
    omega

private lemma halfPowers (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), (2:ℕ)^(m+1-j/2)) ≤ 8*2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m.succ+1=2+m by omega,Finset.sum_range_add]
    have head : (∑ j ∈ Finset.range 2, (2:ℕ)^(2+m-j/2)) = 8*2^m := by
      rw [Finset.sum_range_succ,Finset.sum_range_one]
      change 2^(2+m) + 2^(2+m) = 8*2^m
      rw [pow_add]
      ring
    have tail : (∑ j ∈ Finset.range m, (2:ℕ)^(2+m-(2+j)/2)) ≤ 8*2^m := by
      calc
        _ = ∑ j ∈ Finset.range m, (2:ℕ)^(m+1-j/2) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [show 2+m-(2+j)/2=m+1-j/2 by omega]
        _ ≤ ∑ j ∈ Finset.range (m+1), (2:ℕ)^(m+1-j/2) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ ≤ _ := ih
    rw [head,pow_succ 2 m]
    omega

private lemma quotaLayer (M m j : ℕ) (lm : m=Nat.log 2 M) (hj : j < m+1) :
    (∑ i ∈ Finset.range M, if j < m-Nat.log 2 (i+1)+1 then quota M i else 0) ≤
      8*2^(m+1-j/2) := by
  let L := 2^(m-j+1)
  let U := 2^(m+1-j/2)
  have part : (Finset.range M).filter (fun i => j < m-Nat.log 2 (i+1)+1) ⊆
      Finset.range L := by
    intro i hi
    obtain ⟨im,ok⟩ := Finset.mem_filter.mp hi
    have h := Nat.log_mono_right (b:=2) (show i+1 ≤ M from Finset.mem_range.mp im)
    have le : Nat.log 2 (i+1)+1 ≤ m-j+1 := by omega
    have next := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i+1)
    have upper : 2^(Nat.log 2 (i+1)+1) ≤ L := Nat.pow_le_pow_right (by decide) le
    exact Finset.mem_range.mpr (by omega)
  have maxM : M ≤ 2^(m+1) := by
    rw [lm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  have low : L ≤ U := Nat.pow_le_pow_right (by decide) (by omega)
  have sq : M*L ≤ U^2 := by
    calc
      _ ≤ 2^(m+1)*L := Nat.mul_le_mul_right _ maxM
      _ ≤ U^2 := by
        unfold L U
        rw [← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have sr : Nat.sqrt (M*L) ≤ U := by
    have h := Nat.sqrt_le_sqrt sq
    rwa [Nat.sqrt_eq'] at h
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ Finset.range L, quota M i := Finset.sum_le_sum_of_subset part
    _ = 4*(Nat.sqrt (M*L)+L) := prefixQuota _ _
    _ ≤ 8*U := by omega

end GateWidth.Color

theorem op_3013_weighted_quota (M m : ℕ) (pos : 0<M) (lm : m=Nat.log 2 M) :
    (∑ i ∈ Finset.range M, ((m-Nat.log 2 (i+1)+1)*GateWidth.Color.quota M i)) ≤ 1000*M := by
  have lower : 2^m ≤ M := by
    rw [lm]
    exact Nat.pow_log_le_self 2 (by omega)
  calc
    _ = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (m+1),
        if j < m-Nat.log 2 (i+1)+1 then GateWidth.Color.quota M i else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have eq : (Finset.range (m+1)).filter (fun j => j < m-Nat.log 2 (i+1)+1) =
          Finset.range (m-Nat.log 2 (i+1)+1) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_range]
        omega
      rw [← Finset.sum_filter,eq,Finset.sum_const,Finset.card_range,smul_eq_mul]
    _ = ∑ j ∈ Finset.range (m+1), ∑ i ∈ Finset.range M,
        if j < m-Nat.log 2 (i+1)+1 then GateWidth.Color.quota M i else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (m+1), 8*2^(m+1-j/2) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact GateWidth.Color.quotaLayer M m j lm (Finset.mem_range.mp hj)
    _ ≤ 1000*M := by
      rw [← Finset.mul_sum]
      have h := GateWidth.Color.halfPowers m
      omega
