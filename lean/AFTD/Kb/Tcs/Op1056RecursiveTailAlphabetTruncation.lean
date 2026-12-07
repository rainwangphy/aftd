import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_recursive_tail_alphabet_truncation

Topic: combinatorics   Node: 64b6d0c7a487

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Cap each later alphabet at its own geometric bound, retaining a spare symbol beyond the information product.

Suppose the ordered alphabets through index j and the product of those strictly before j are at most H. Assume all alphabets are at least two and all recursive inequalities after j hold. There is an ordered truncation agreeing through j, with every alphabet between two and (H+1) times 2 raised to the length n, preserving the recursive inequalities after j and well-coveredness at power n-j.
-/

theorem op1056_recursive_tail_alphabet_truncation (n H : ℕ) (a : Fin n → ℕ) (j : Fin n)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (head : ∀ i,i ≤ j → a i ≤ H) (product : (∏ i∈Finset.Iio j, a i) ≤ H)
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ∃ b : Fin n → ℕ, (∀ i,i ≤ j → b i=a i) ∧
      (∀ i,2 ≤ b i ∧ b i ≤ (H+1)*2^n) ∧ Monotone b ∧
      (∀ k,j < k → 1+∑ i∈Finset.Iio k,(b i-1) ≤ b k) ∧
      (simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (n-j.val)) ↔
      simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs b) (n-j.val))) := by
  classical
  let L (k : ℕ) := (H+1)*2^k
  have inc : Monotone L := fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  have big (k : ℕ) : H+1 ≤ L k := by simpa [L] using inc (Nat.zero_le k)
  have sum (k : ℕ) : (∑ i∈Finset.range k,L i)+(H+1)=L k := by
    induction k with
    | zero => simp [L]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change _=(H+1)*2^(k+1)
      rw [pow_succ,Nat.mul_two,Nat.mul_add]
      change _=L k+L k; omega
  let b (i : Fin n) := min (a i) (L i.val)
  have same (i : Fin n) (hi : i ≤ j) : b i=a i := min_eq_left ((head i hi).trans (by have := big i.val; omega))
  refine ⟨b,same,?_,fun _ _ h => min_le_min (mono h) (inc h),?_,?_⟩
  · intro i
    have hH := head j le_rfl
    have := lo j
    exact ⟨le_min (lo i) (by have := big i.val; omega), (min_le_right _ _).trans (inc i.isLt.le)⟩
  · intro k jk
    apply le_min
    · have h := Finset.sum_le_sum (s:=Finset.Iio k) (fun i _ =>
        Nat.sub_le_sub_right (show b i≤a i from min_le_left _ _) 1)
      have := tail k jk; omega
    · have h : (∑ i∈Finset.Iio k,(b i-1)) ≤ ∑ i∈Finset.Iio k,L i.val :=
        Finset.sum_le_sum (fun i _ => (Nat.sub_le _ _).trans (min_le_right _ _))
      have eq : (∑ i∈Finset.Iio k,L i.val)=∑ i∈Finset.range k.val,L i := by
        apply Finset.sum_bij (fun i _ => i.val)
        · intro i hi; exact Finset.mem_range.mpr (show i < k from Finset.mem_Iio.mp hi)
        · exact fun _ _ _ _ e => Fin.ext e
        · intro i hi
          have ik := Finset.mem_range.mp hi
          exact ⟨⟨i,ik.trans k.isLt⟩,Finset.mem_Iio.mpr (show i < k.val from ik),rfl⟩
        · intro i _; rfl
      rw [eq] at h
      have := sum k.val
      omega
  · have hb : (∏ i∈Finset.Iio j,b i)=(∏ i∈Finset.Iio j,a i) :=
      Finset.prod_congr rfl (fun i hi => same i (Finset.mem_Iio.mp hi).le)
    have eq := op1056_hamming_power_finite_alphabet_reduction (Finset.Iio j) a b H product
      (hb ▸ product) (fun i => by have := big i.val; dsimp [b]; omega)
    simpa using eq
