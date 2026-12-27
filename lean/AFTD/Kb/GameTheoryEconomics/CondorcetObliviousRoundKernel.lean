import AFTD.Prelude

/-!
# condorcet_oblivious_round_kernel

Topic: social_choice   Node: d962894fbcb6

Provenance: helper lemma. OP-4157, IN-2930. For the passage from rank probabilities to exact finite seeds in state/campaigns/condorcet_oblivious_sampling_ceiling/fresh_inputs.md, part of the one-voter method question.

Let I be finite, n≥2 and L>0 natural, and d be nonnegative integer weights on I summing to L. Let P be a real matrix with rows indexed by I and columns indexed by Fin n. Suppose each row sums to 1, every entry is at least a common positive real ε, and every d-weighted column sum is L/n. Then there are a natural k and nonnegative integer entries G with all row sums n^(k+1) and all d-weighted column sums L n^k, such that G/n^(k+1) differs from P by strictly less than ε in every entry.
-/

open Finset
set_option maxHeartbeats 2500000

theorem condorcet_oblivious_round_kernel
    {I : Type} [Fintype I] (n L : ℕ) (hn : 2 ≤ n) (hL : 0 < L)
    (d : I → ℕ) (hd : ∑ i, d i = L) (P : I → Fin n → ℝ) (ε : ℝ) (he : 0 < ε)
    (hP : ∀ i j, ε ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (hc : ∀ j, ∑ i, (d i : ℝ)*P i j = (L:ℝ)/n) :
    ∃ k : ℕ, ∃ G : I → Fin n → ℕ,
      (∀ i, ∑ j, G i j = n^(k+1)) ∧
      (∀ j, ∑ i, d i * G i j = L*n^k) ∧
      ∀ i j, |(G i j : ℝ)/(n:ℝ)^(k+1) - P i j| < ε := by
  classical
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by positivity
  have hLR : (0:ℝ) < L := by positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*n*(L:ℝ)/ε) hn1
  let M : ℕ := n^k
  have hm : 2*(n:ℝ)*L < (M:ℝ)*ε := by
    simpa [M] using (div_lt_iff₀ he).mp hk
  let R (i : I) (j : Fin n) : ℤ := ⌊(M:ℝ)*P i j / (n*L:ℝ)⌋
  let V (i : I) (j : Fin n) : ℤ := n*R i j - ∑ l, R i l
  let B (j : Fin n) : ℤ := ∑ i, (d i : ℤ)*V i j
  let A (i : I) (j : Fin n) : ℤ := M + (n:ℤ)*((L:ℤ)*V i j - B j)
  have hV (i) : ∑ j, V i j = 0 := by
    simp only [V,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sub_self]
  have hB : ∑ j, B j = 0 := by
    unfold B
    rw [sum_comm]
    simp only [← mul_sum,hV,mul_zero,sum_const_zero]
  have Ar (i) : ∑ j, A i j = (n:ℤ)^(k+1) := by
    simp only [A,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,sum_sub_distrib,hV,hB,M,Nat.cast_pow]
    ring
  have Ac (j) : ∑ i, (d i : ℤ)*A i j = (L:ℤ)*M := by
    have hd' : ∑ i, (d i : ℤ) = L := by exact_mod_cast hd
    have id (i) : (d i : ℤ)*A i j =
        (d i : ℤ)*M + (n:ℤ)*L*((d i : ℤ)*V i j) - (d i : ℤ)*((n:ℤ)*B j) := by
      unfold A; ring
    simp_rw [id]
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,← sum_mul,hd']
    unfold B
    ring
  let E (i : I) (j : Fin n) := (M:ℝ)*P i j - (n:ℝ)*L*R i j
  have hE (i j) : 0 ≤ E i j ∧ E i j ≤ (n:ℝ)*L := by
    have h0 : 0 < (n:ℝ)*L := by positivity
    have h1 : (R i j : ℝ) ≤ (M:ℝ)*P i j / (n*L:ℝ) := Int.floor_le _
    have h2 : (M:ℝ)*P i j / (n*L:ℝ) < (R i j : ℝ) + 1 := Int.lt_floor_add_one _
    unfold E
    constructor
    · linarith only [(le_div_iff₀ h0).mp h1]
    · linarith only [(div_lt_iff₀ h0).mp h2]
  let Z (i : I) (j : Fin n) := (L:ℝ)*V i j - (M:ℝ)*P i j + (M:ℝ)/n
  have hZ (i j) : |Z i j| ≤ (n:ℝ)*L := by
    have hsum : (∑ l, E i l) = (M:ℝ) - (n:ℝ)*L*∑ l, (R i l : ℝ) := by
      simp only [E,sum_sub_distrib,← mul_sum,hr,mul_one]
    have lo := sum_nonneg (s:=univ) fun l _ => (hE i l).1
    have hi := sum_le_sum (s:=univ) fun l _ => (hE i l).2
    rw [hsum] at lo hi
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
    have id : Z i j + E i j = (M:ℝ)/n - (L:ℝ)*∑ l, (R i l : ℝ) := by
      unfold Z V E
      push_cast
      ring
    have le : 0 ≤ Z i j + E i j := by
      rw [id, sub_nonneg, le_div_iff₀ hnR]
      linarith only [lo]
    have ge : Z i j + E i j ≤ (n:ℝ)*L := by
      rw [id,sub_le_iff_le_add,div_le_iff₀ hnR]
      linarith only [hi]
    rw [abs_le]
    constructor <;> linarith only [le,ge,(hE i j).1,(hE i j).2]
  have hB' (j) : |(B j:ℝ)| ≤ (n:ℝ)*L := by
    have hd' : ∑ i, (d i : ℝ) = L := by exact_mod_cast hd
    have hsum : (∑ i, (d i:ℝ)*Z i j) = (L:ℝ)*B j := by
      have id (i) : (d i:ℝ)*Z i j =
          (L:ℝ)*((d i:ℝ)*V i j) - (M:ℝ)*((d i:ℝ)*P i j) + (d i:ℝ)*((M:ℝ)/n) := by
        unfold Z; ring
      simp_rw [id]
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,hd',hc]
      unfold B
      push_cast
      ring
    apply le_of_mul_le_mul_left _ hLR
    rw [← abs_of_pos hLR]
    calc
      |(L:ℝ)| * |(B j:ℝ)| = |∑ i, (d i:ℝ)*Z i j| := by rw [hsum,abs_mul]
      _ ≤ ∑ i, |(d i:ℝ)*Z i j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (d i:ℝ)*((n:ℝ)*L) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hZ i j) (by positivity)
      _ = _ := by rw [← sum_mul,hd',abs_of_pos hLR]
  have hA (i j) : |(A i j:ℝ)/(n:ℝ)^(k+1)-P i j| < ε := by
    have hM : (n:ℝ)^(k+1) = (n:ℝ)*M := by simp [M,pow_succ,mul_comm]
    have eq : (A i j:ℝ) - (n:ℝ)^(k+1)*P i j = (n:ℝ)*(Z i j - B j) := by
      rw [hM]
      unfold A Z
      push_cast
      field_simp
      ring
    rw [div_sub' (by positivity),abs_div,abs_of_pos (show (0:ℝ)< (n:ℝ)^(k+1) by positivity),
      div_lt_iff₀ (by positivity)]
    rw [eq,abs_mul,abs_of_pos hnR,hM]
    have h := (abs_sub _ _).trans (add_le_add (hZ i j) (hB' j))
    linarith only [mul_le_mul_of_nonneg_left h hnR.le, mul_lt_mul_of_pos_left hm hnR]
  have ha (i j) : 0 ≤ A i j := by
    have low := (abs_lt.mp (hA i j)).1
    have hv : 0 < (A i j:ℝ)/(n:ℝ)^(k+1) := by linarith [hP i j]
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ)< (n:ℝ)^(k+1))).mp hv
    rw [zero_mul] at hh
    exact_mod_cast hh.le
  refine ⟨k,fun i j => (A i j).toNat,?_,?_,?_⟩
  · intro i
    apply Int.ofNat_inj.mp
    push_cast
    simp_rw [Int.toNat_of_nonneg (ha i _)]
    exact Ar i
  · intro j
    apply Int.ofNat_inj.mp
    push_cast
    simp_rw [Int.toNat_of_nonneg (ha _ j)]
    simpa [M] using Ac j
  · intro i j
    have heq : ((A i j).toNat:ℝ) = (A i j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (ha i j)
    rw [heq]
    exact hA i j
