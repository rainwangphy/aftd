import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamPolynomialAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_subexponential_bound

Topic: combinatorics   Node: 0b63f04b4cd6

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. A uniform upper bound on the general conjecture using ulam_sqrt_concentration and the prior AFTD result ulam_polynomial_anticode. Compare the exponential loss in arXiv:2403.02276 and the exponential threshold in arXiv:2612.40620. See experiment 97996.

For every 1≤d≤n the size of a family of Ulam diameter at most d is at most n!/(n−d)! times min(n,2^50 d^6) to the power 2700+51 floor(sqrt(d)). Thus the multiplicative loss is subexponential in d, uniformly in n.
-/

namespace UCost
lemma fit (d : ℕ) :
    let h := 2700+51*d.sqrt
    2592*(d+h) ≤ h*h ∧ d+h+1 ≤ 2^h ∧ 0 < h := by
  let h := 2700+51*d.sqrt
  have cost : 2592*(d+h) ≤ h*h := by
    have lim : d < (d.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    unfold h
    nlinarith
  have exp (k : ℕ) (lo : 5 ≤ k) : k*k+1 ≤ 2^k := by
    induction k,lo using Nat.le_induction with
    | base => decide
    | succ k lo ih =>
      rw [pow_succ]
      nlinarith
  exact ⟨cost,le_trans (show d+h+1 ≤ h*h+1 by omega) (exp h (by omega)),by omega⟩

lemma fac {w h t m : ℕ} (eq : t = w+h) (le : t ≤ m) :
    t.factorial ≤ w.factorial * m^h := by
  have hl : h ≤ t := by omega
  conv_lhs => rw [← Nat.factorial_mul_descFactorial hl,show t-h=w by omega]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left le _))
end UCost
open UBound Finset

theorem ulam_subexponential_bound {n d : ℕ} (hd : 1 ≤ d) (dn : d ≤ n)
    (F : Fam n) (ok : Anti F d) :
    F.card * (n-d).factorial ≤ n.factorial * (min n (2^50*d^6))^(2700+51*d.sqrt) := by
  classical
  let h := 2700+51*d.sqrt
  rcases le_or_gt n (2^50*d^6) with small|large
  · rw [min_eq_left small]
    by_cases ne : F.Nonempty
    · rcases le_or_gt h (n-d) with le|lt
      · let w := n-d-h
        obtain ⟨cost,cheap,hp⟩ := UCost.fit d
        obtain ⟨j,mass,_⟩ := ulam_sqrt_concentration
          (show n = d+(w+h) by omega) F ne ok cost cheap hp
        have tight : F.card * w.factorial ≤ n.factorial :=
          (Nat.le_mul_of_pos_right _ (show 0 < 2^j by positivity)).trans mass
        calc
          _ ≤ F.card * (w.factorial * n^h) :=
            Nat.mul_le_mul_left _ (UCost.fac (by omega) (by omega))
          _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ tight
      have cnt : F.card ≤ n.factorial := by
        simpa only [Word,Fintype.card_perm,Fintype.card_fin] using card_le_univ F
      exact Nat.mul_le_mul cnt ((Nat.factorial_le_pow _).trans
        ((Nat.pow_le_pow_left (Nat.sub_le n d) _).trans (Nat.pow_le_pow_right (by omega) lt.le)))
    simp [not_nonempty_iff_eq_empty.mp ne]
  have sharp : F.card ≤ n.descFactorial d :=
    (ulam_polynomial_anticode n d (by omega) dn large).1.2 ⟨F,ok,rfl⟩
  rw [min_eq_right large.le]
  have dp : 0 < d := hd
  calc
    _ ≤ n.descFactorial d * (n-d).factorial := Nat.mul_le_mul_right _ sharp
    _ = n.factorial := by rw [mul_comm,Nat.factorial_mul_descFactorial dn]
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
