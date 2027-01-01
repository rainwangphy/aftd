import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_linear_anticode

Topic: combinatorics   Node: 899a9d11ef09

Provenance: original. Related work: IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Sharp linear range for the general conjecture from the local step. Theorem 1.2 of arXiv:2612.40620 has an exponential threshold, and the previous unconditional AFTD threshold in ulam_quadratic_anticode was quadratic.

Let t=n−d be at least 2^2048 and at least 4096d. Every family of permutations of Ulam diameter at most d with at least n falling d members consists of all permutations fixing one order on t labels. In particular the sharp bound and uniqueness hold for all sufficiently large n when d≤n/4097.
-/

namespace USlice

lemma shrink {r u : ℕ} (large : 2^22 * (r+1)^3 < u) :
    ∃ k : ℕ, r+2 ≤ k ∧ 2*k+1+2*k*r < u ∧ 2592*(8*(r+1)*(u+1)+2*k) ≤ k*k := by
  let p := r+1
  let k := u/(4*p)
  have pp : 0 < p := Nat.succ_pos _
  have divpos : 0 < 4*p := by omega
  have sq : p ≤ p^2 := by simpa [pow_two] using Nat.mul_le_mul_left p pp
  have low : 2^20*p^2 ≤ k := by
    apply (Nat.le_div_iff_mul_le divpos).mpr
    calc
      _ = 2^22*(r+1)^3 := by unfold p; ring
      _ ≤ u := large.le
  have rk : r+2 ≤ k := by
    change p+1 ≤ k
    omega
  have kp : 0 < k := by omega
  have up : u+1 ≤ 4*p*(k+1) := by
    have rem := Nat.mod_lt u divpos
    have eq : u%(4*p)+4*p*k = u := Nat.mod_add_div _ _
    rw [mul_add,mul_one]
    omega
  refine ⟨k,rk,?_,?_⟩
  · have fit : 4*(k*p) ≤ u := by
      rw [show 4*(k*p) = k*(4*p) by ring]
      exact Nat.div_mul_le_self _ _
    have pos : 0 < k*p := Nat.mul_pos kp pp
    rw [show 2*k+1+2*k*r = 2*(k*p)+1 by unfold p; ring]
    omega
  have main : 8*p*(u+1) ≤ 64*p^2*k := by
    calc
      _ ≤ 8*p*(4*p*(2*k)) :=
        Nat.mul_le_mul_left _ (up.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by ring
  have extra : 2*k ≤ 2*p^2*k := Nat.mul_le_mul_right _ (by omega)
  calc
    2592*(8*p*(u+1)+2*k) ≤ 2592*(64*p^2*k+2*p^2*k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add main extra)
    _ = (171072*p^2)*k := by ring
    _ ≤ k*k := Nat.mul_le_mul_right _ (by omega)

lemma cheap {r k t : ℕ} (log : t ≤ 2^r) (rk : r+2 ≤ k) : 2*t+1 ≤ 2^k := by
  have pos : 0 < (2 : ℕ)^r := Nat.pow_pos (by decide)
  calc
    2*t+1 ≤ 2^r*4 := by omega
    _ = 2^(r+2) := by rw [pow_add]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) rk

lemma scale {r u t : ℕ} (log : t ≤ 2^r) :
    (2*t+1)^2 * (2*t*(t+1))^u ≤ 2^(8*(r+1)*(u+1)) := by
  have left : 2*t+1 ≤ 2^(r+2) := cheap log le_rfl
  have right : 2*t*(t+1) ≤ (2^(r+2))^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ (2^(r+2))^2 * ((2^(r+2))^2)^u :=
      Nat.mul_le_mul (Nat.pow_le_pow_left left _) (Nat.pow_le_pow_left right _)
    _ = (2^((r+2)*2))^(u+1) := by rw [pow_mul 2 (r+2),pow_succ' _ u]
    _ = 2^((r+2)*2*(u+1)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

end USlice

namespace USlice

lemma baseprice {r u t d : ℕ} (done : u ≤ 2^22 * (r+1)^3)
    (size : 2^420*(r+1)^48 < t) (ratio : 4096*d ≤ t) :
    let J := 8*(r+1)*(u+1)
    2048*(d+(3*J+2)^3) ≤ t ∧ 2^54*(128*J^2)^6 < t := by
  let R := r+1
  have rp : 0 < R := Nat.succ_pos r
  change u ≤ 2^22 * R^3 at done
  change 2^420 * R^48 < t at size
  intro J
  have bound : J ≤ 2^26 * R^4 := by
    have pos : 0 < R^3 := by positivity
    have more : u+1 ≤ 2^23 * R^3 := by omega
    calc
      J ≤ 8*R*(2^23 * R^3) := Nat.mul_le_mul_left _ more
      _ = 2^26 * R^4 := by ring
  constructor
  · have pos : 0 < R^4 := by positivity
    have step : 3*J+2 ≤ 2^28 * R^4 := by omega
    have small : 4096*(3*J+2)^3 < t := by
      calc
        _ ≤ 4096*(2^28 * R^4)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step _)
        _ = 2^96 * R^12 := by simp only [mul_pow, ← pow_mul, ← mul_assoc]; rfl
        _ ≤ 2^420 * R^48 := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (by decide : 96 ≤ 420)) (Nat.pow_le_pow_right rp (by decide))
        _ < t := size
    omega
  calc
    _ ≤ 2^54*(128*(2^26 * R^4)^2)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)) _)
    _ = 2^408 * R^48 := by
      simp only [mul_pow, ← pow_mul, ← mul_assoc]; rfl
    _ ≤ 2^420 * R^48 := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by decide))
    _ < t := size

end USlice

namespace USlice

private lemma limit_power (k : ℕ) (hk : 32 ≤ k) : 64*(k+1) ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma limit {t : ℕ} (ht : 2^2048 ≤ t) : ∃ r : ℕ, t ≤ 2^r ∧ 2^420*(r+1)^48 < t := by
  let r := Nat.clog 2 t
  have upper : t ≤ 2^r := Nat.le_pow_clog (by decide) t
  have large : 2048 ≤ r := le_of_not_gt fun low =>
    (ht.trans upper).not_gt (Nat.pow_lt_pow_right (by decide) low)
  refine ⟨r, upper, ?_⟩
  clear ht upper
  have pred : r-1 < r := by omega
  have scale : 32 ≤ r/64 := by omega
  have width : r+1 ≤ 2^(r/64) :=
    le_trans (by omega : r+1 ≤ 64*(r/64+1)) (limit_power _ scale)
  have exp : 420+(r/64)*48 < r-1 := by omega
  calc
    2^420*(r+1)^48 ≤ 2^420*(2^(r/64))^48 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _)
    _ = 2^(420+(r/64)*48) := by rw [pow_add, pow_mul]
    _ < 2^(r-1) := Nat.pow_lt_pow_right (by decide) exp
    _ < t := Nat.pow_lt_of_lt_clog (show r-1 < Nat.clog 2 t from pred)

end USlice

namespace USlice
open UBound Finset

lemma budget {M p c t u : ℕ} (Z : ℕ) (ze : Z = (2*t+1)^2) (ut : u ≤ t)
    (cap : Z*M ≤ Z*p + (t-u)*M) (loss : Z*(p-c) ≤ M) :
    (2*t)*M ≤ (2*t+1)*c ∧ ∀ v < u, Z*M ≤ Z*c+(t-v)*M := by
  have all : Z*M ≤ Z*c + ((t-u)+1)*M := by
    have up := Nat.mul_le_mul_left Z (show p ≤ c + (p-c) by omega)
    rw [mul_add] at up
    rw [add_mul,one_mul]
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t+1 by omega)
    have g := Nat.mul_le_mul_right M (show t-u+1 ≤ 2*t+1 by omega)
    have E : Z*M = (2*t+1)*(2*t*M) + (2*t+1)*M := by rw [ze]; ring
    rw [← mul_assoc (2*t+1) (2*t+1),← pow_two,← ze]
    omega
  intro v vu
  exact all.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega)))

end USlice

open USlice Finset UBound

theorem ulam_linear_anticode {n t d : ℕ} (dn : n = d+t) (large : 2^2048 ≤ t)
    (ratio : 4096*d ≤ t) (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  have ht : 4 ≤ t := (show 4 ≤ (2:ℕ)^2 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 2048)).trans large)
  obtain ⟨r,log,test⟩ := USlice.limit large
  clear large
  let M := n.descFactorial d
  let w := t/2
  let Z := (2*t+1)^2
  have wc : 2*w ≤ t := by unfold w; omega
  have wp : 0 < w := by unfold w; omega
  have wd : 1024*d ≤ w := by unfold w; omega
  have step (u : ℕ) (ut : u ≤ t) (P : Fam n) (pf : P ⊆ F)
      (cap : Z*M ≤ Z*P.card + (t-u)*M) (W : Pool n) (wt : W.card = t)
      (a : Word n) (near : ∀ b ∈ P, UBound.dist a b W ≤ u) :
      ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
    induction u using Nat.strong_induction_on generalizing P W a with
    | h u ih =>
      let J := 8*(r+1)*(u+1)
      have price : Z*(2*t*(t+1))^u ≤ 2^J := USlice.scale log
      obtain ⟨C,cp,loss,readyP⟩ := certify dn P W wt wp wc price
        (local_split P W a wt ht near)
      have cf := cp.trans pf
      rw [card_sdiff_of_subset cp] at loss
      obtain ⟨good,cont⟩ := budget Z rfl ut cap loss
      have ready (b) (hb : b ∈ C) : Ready F W t J w b := by
        obtain ⟨G,gp,rest⟩ := readyP b hb
        exact ⟨G,gp.trans pf,rest⟩
      by_cases done : u ≤ 2^22 * (r+1)^3
      · have val : 2048*(d+(3*J+2)^3) ≤ t ∧ 2^54*(128*J^2)^6 < t :=
          baseprice done test ratio
        exact finish dn ht (by unfold w; omega) wc val.2 F anti W wt big C cf good ready
      obtain ⟨k,rk,small,cost⟩ := shrink (lt_of_not_ge done)
      have half : n.descFactorial d ≤ 2*C.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
        rw [← mul_assoc]
        exact good.trans (Nat.mul_le_mul_right _ (by omega))
      have cheapn : n+1 ≤ 2^k := le_trans (by omega : n+1 ≤ 2*t+1) (cheap log rk)
      obtain ⟨V,vt,z,close⟩ := ulam_slice_contraction dn log (by omega : 2*k ≤ t)
        (by omega) cost cheapn wd wp F C anti cf half W wt ready
      exact ih _ small (by omega) C cf (cont _ small) V vt z close
  obtain ⟨W,_,wt⟩ := exists_subset_card_eq
    (show t ≤ (univ : Pool n).card by rw [card_univ,Fintype.card_fin]; omega)
  refine step t le_rfl F (Subset.refl F) ?_ W wt 1 ?_
  · exact (Nat.mul_le_mul_left Z big).trans (Nat.le_add_right _ _)
  intro b _
  obtain ⟨D,sub,eq,_⟩ := deletion 1 b W
  exact eq.ge.trans ((card_le_card sub).trans wt.le)
