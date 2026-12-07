import AFTD.Prelude

/-!
# op1056_finite_support_window

Topic: combinatorics   Node: 91b24ec4515b

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Apply the weighted binomial theorem to bound a single coefficient, then compare the exponential terms inductively.

For nonnegative integer weights on j positions totaling at most D, and s at least 4j+3, the sum of weight i times binomial(s+j-1-i,s) is at most 2 raised to (s-1) times D.
-/

namespace WCPSupport
private theorem binomial_growth (j s : ℕ) (hs : 4*j+3 ≤ s) :
    (s+j).choose s ≤ 2^(s-1) := by
  have weighted : 2^s*(s+j).choose s ≤ 3^(s+j) := by
    rw [show (3:ℕ)=2+1 by decide,add_pow]
    simpa only [one_pow,mul_one,Nat.cast_id] using
      (Finset.single_le_sum (f:=fun i => (2:ℕ)^i*1^(s+j-i)*(s+j).choose i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show s<s+j+1 by omega)))
  have base (v : ℕ) : 2*3^(5*v+3) ≤ 4^(4*v+3) := by
    induction v with
    | zero => decide
    | succ v ih =>
      rw [show 5*(v+1)+3=(5*v+3)+5 by omega,show 4*(v+1)+3=(4*v+3)+4 by omega,pow_add (3:ℕ) (5*v+3) 5,pow_add (4:ℕ) (4*v+3) 4]
      norm_num; omega
  have allK (k : ℕ) : 2*3^((4*j+3+k)+j) ≤ 4^(4*j+3+k) := by
    induction k with
    | zero => simpa [show 4*j+3+j=5*j+3 by omega] using base j
    | succ k ih =>
      rw [show 4*j+3+(k+1)+j=(4*j+3+k+j)+1 by omega,
        show 4*j+3+(k+1)=(4*j+3+k)+1 by omega,pow_succ,pow_succ]
      omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hs
  have hh : 2*3^(s+j) ≤ 4^s := by rw [e]; exact allK k
  have h4 : (4:ℕ)^s=2^s*(2^s) := by rw [show (4:ℕ)=2*2 by decide,mul_pow]
  rw [h4] at hh
  have hle : 2^s*(2*(s+j).choose s) ≤ 2^s*(2^s) := by nlinarith [weighted]
  have small := Nat.le_of_mul_le_mul_left hle (show 0<2^s by positivity)
  have twice : (2:ℕ)^s=2^(s-1)*2 := by
    calc 2^s=2^((s-1)+1) := by congr 1; omega
         _ = _ := pow_succ ..
  rw [twice] at small
  omega
end WCPSupport

theorem op1056_finite_support_window (j s : ℕ) (b : Fin j → ℕ) (D : ℕ)
    (hb : ∑ i,b i ≤ D) (hs : 4*j+3 ≤ s) :
    ∑ i,(s+j-1-i.val).choose s*b i ≤ 2^(s-1)*D := by
  calc ∑ i,(s+j-1-i.val).choose s*b i ≤ ∑ i,2^(s-1)*b i := by
        exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right (b i)
          ((Nat.choose_le_choose s (show s+j-1-i.val ≤ s+j by omega)).trans (WCPSupport.binomial_growth j s hs)))
       _ = 2^(s-1)*∑ i,b i := (Finset.mul_sum _ _ _).symm
       _ ≤ _ := Nat.mul_le_mul_left _ hb
