import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoSidedLoss
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_frequent_suborder

Topic: combinatorics   Node: 124a862116fb

Provenance: original. Related work: IN-3847, OP-4544. Two-sided comparison in state/campaigns/ulam_anticode_conjecture/coupling.md Sections 1–4, for arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

Let n,t,q,u,w be natural numbers with 64 ≤ u, 1 ≤ w ≤ u, 2^(4u) ≤ q, 5q < t ≤ 6q, t ≤ 2^(8u) and n+2 ≤ 2^(8uw). Let X and Y be finite sets of permutations on Fin n, viewed as maps from positions to labels. Suppose n! ≤ t! times |X| and n! ≤ t! times |Y| as inequalities of natural numbers. Suppose also that every x in X and y in Y have longest common subsequence of length at least t. Then there exist F in {X,Y}, a subset I of Fin n of size q, and a permutation a of Fin n such that |F| is strictly smaller than (2^20 u)^(512wq) times the number of x in F satisfying, for all i,j in I, that x⁻¹(i)<x⁻¹(j) if and only if a⁻¹(i)<a⁻¹(j).
-/

set_option maxHeartbeats 1200000

namespace UFrequent
open Finset UBound
variable {n t q u w : ℕ}

lemma power (hu : 64 ≤ u) : 64*u^2 ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ 2 u]
    nlinarith

lemma volume (hu : 64 ≤ u) (h : 2^(4*u) ≤ q) :
    2^20 * (48*u*q+1) ≤ q^2 := by
  have pos : 0 < q := lt_of_lt_of_le (by positivity) h
  have a : u ≤ 2^u := le_trans (by nlinarith) (power hu)
  have e : 2^26 * u ≤ q := by
    refine (Nat.mul_le_mul_left (2^26) a).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 26+u ≤ 4*u)).trans h
  have p : 1 ≤ u*q := Nat.mul_pos (by omega) pos
  nlinarith [Nat.mul_le_mul_right q e]

lemma cost (hu : 64 ≤ u) (h : 2^(4*u) ≤ q) (wu : w ≤ u)
    (nn : n+2 ≤ 2^(8*u*w)) :
    96*(n:ℝ)*((n+2)^6 : ℕ) < Real.exp ((q:ℝ)*((2:ℝ)^u)⁻¹^2/1024) := by
  have lo : (2:ℝ)^(4*u) ≤ q := by exact_mod_cast h
  have l : (2:ℝ)^u ≤ (q:ℝ)*((2:ℝ)^u)⁻¹^2/1024 := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ)<1024),
      le_div_iff₀ (by positivity)]
    calc
      _ = (2:ℝ)^(u+10+u*2) := by rw [pow_add,pow_add,pow_mul]; norm_num
      _ ≤ _ := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : u+10+u*2 ≤ 4*u)).trans lo
  have d : 7+56*u*w ≤ 2^u := by
    refine le_trans ?_ (power hu)
    nlinarith [Nat.mul_le_mul_left u wu]
  have m : 96*n*(n+2)^6 ≤ 2^(7+56*u*w) := by
    calc
      _ ≤ 2^7 * 2^(8*u*w) * (2^(8*u*w))^6 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (by omega)) (Nat.pow_le_pow_left nn 6)
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; ring
  have z : 0 < 7+56*u*w := by omega
  calc
    _ ≤ (2:ℝ)^(7+56*u*w) := by exact_mod_cast m
    _ < Real.exp 1 ^ (7+56*u*w) :=
      pow_lt_pow_left₀ (by linarith only [Real.exp_one_gt_d9]) (by norm_num) z.ne'
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
      exact le_trans (by exact_mod_cast d) l

lemma gain (hu : 64 ≤ u) (wp : 0 < w) (nn : n+2 ≤ 2^(8*u*w)) :
    let s := 2 - 1 / (256*(w:ℝ))
    1 < s ∧ s < 2 ∧
    800*((2:ℝ)^u)⁻¹ ≤ (s-1)*(((n+2)^6:ℕ):ℝ)^(2*(s-2)) := by
  intro s
  let H := 128*w
  let N : ℝ := ((n+2)^6:ℕ)
  have ww : (1 : ℝ) ≤ w := by exact_mod_cast wp
  have ws : (0 : ℝ) < 256*w := by positivity
  have a : (1:ℝ)/2 ≤ s-1 := by
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith only [ww] : (2:ℝ) ≤ 256*w)
    unfold s
    linarith
  refine ⟨by linarith only [a],sub_lt_self _ (by positivity),?_⟩
  have hh : 0 < H := by unfold H; positivity
  have np : 0 < N := by unfold N; positivity
  have ex : 2*(s-2) = - (H:ℝ)⁻¹ := by unfold s H; push_cast; field_simp; ring
  have sz : N ≤ ((2:ℝ)^(u-11))^H := by
    unfold N H
    exact_mod_cast (show (n+2)^6 ≤ (2^(u-11))^(128*w) from by
      refine (Nat.pow_le_pow_left nn 6).trans ?_
      rw [← pow_mul,← pow_mul]
      apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      have r := Nat.mul_le_mul_right w (show 8*u*6 ≤ (u-11)*128 by omega)
      nlinarith only [r])
  have t : N^((H:ℝ)⁻¹) ≤ (2:ℝ)^(u-11) := by
    have e := Real.rpow_le_rpow np.le sz (inv_nonneg.mpr (Nat.cast_nonneg H))
    rwa [← Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ (by positivity),Real.rpow_one] at e
  rw [ex,Real.rpow_neg np.le]
  refine le_trans ?_ (mul_le_mul a (inv_anti₀ (by positivity) t) (by positivity) (by positivity))
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (2:ℝ)^u = 2^(u-11)*2^11 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [e]
  linarith only [show 0 < (2:ℝ)^(u-11) by positivity]
end UFrequent


namespace UFrequent
open Finset UBound
variable {n t q u w : ℕ}

lemma bill (up : 0 < u) (qp : 0 < q) :
    16 * (((256*(48*u*q+1)).choose q : ℕ) : ℝ) ≤ (2^20*(u:ℝ))^q := by
  let K := 256*(48*u*q+1)
  have k : (K:ℝ) ≤ (2^14*(u:ℝ))*q := by
    exact_mod_cast (show K ≤ (2^14*u)*q from by
      unfold K
      nlinarith only [show 1 ≤ u*q from Nat.mul_pos up qp])
  have a : (K.choose q : ℝ) ≤ (2^14*(u:ℝ))^q * 3^q := by
    calc
      _ ≤ (K:ℝ)^q / q.factorial := Nat.choose_le_pow_div q K
      _ ≤ _ := by
        refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg K) k q)
          (Nat.cast_nonneg q.factorial)).trans ?_
        rw [mul_pow,mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg q) q).trans ?_
        rw [← mul_one (q:ℝ),Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  have m : (16:ℝ) ≤ 16^q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (show 1 ≤ q from qp)
  refine (mul_le_mul m a (by positivity) (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Nat.cast_nonneg (α := ℝ) u]

lemma rare (up : 0 < u) (qp : 0 < q) (wp : 0 < w)
    (lo : (1:ℝ) < 2-1/(256*w)) :
    let s := 2-1/(256*(w:ℝ))
    let p := ((2^20*(u:ℝ))^(512*w*q))⁻¹
    0 < p ∧ p ≤ 1 ∧
      16 * (((256*(48*u*q+1)).choose q : ℕ) : ℝ) * p^(2/s-1) ≤ 1 := by
  intro s p
  let H := 512*w
  let R := 2^20*(u:ℝ)
  have hp : 0 < H := by unfold H; positivity
  have r : 1 ≤ R := by unfold R; exact_mod_cast (show 1 ≤ 2^20*u from by omega)
  have rp : 0 < R := zero_lt_one.trans_le r
  have pp : 0 < p := by unfold p; positivity
  have pu : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ r)
  refine ⟨pp,pu,?_⟩
  have sp : 0 < s := zero_lt_one.trans lo
  have ws : (0:ℝ) < w := by positivity
  have eta : (H:ℝ)⁻¹ ≤ 2/s-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ sp]
    unfold H s
    push_cast
    field_simp
    nlinarith
  have cost : p^((H:ℝ)⁻¹) = (R^q)⁻¹ := by
    change ((R^(H*q))⁻¹)^((H:ℝ)⁻¹) = _
    rw [Nat.mul_comm H q,pow_mul,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul
      (by positivity),mul_inv_cancel₀ (by positivity),Real.rpow_one]
  refine (mul_le_mul (bill up qp) (Real.rpow_le_rpow_of_exponent_ge pp pu eta)
    (by positivity) (by positivity)).trans ?_
  rw [cost]
  exact (mul_inv_cancel₀ (pow_ne_zero _ rp.ne')).le

lemma mass (qhi : t ≤ 6*q) (thi : t ≤ 2^(8*u)) (F : Fam n)
    (large : n.factorial ≤ t.factorial * F.card) :
    n.factorial ≤ 2^(48*u*q)*F.card := by
  refine large.trans (Nat.mul_le_mul_right _ ?_)
  refine (Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left thi t).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  nlinarith [Nat.mul_le_mul_left (8*u) qhi]
end UFrequent

theorem ulam_frequent_suborder {n t q u w : ℕ}
    (hu : 64 ≤ u) (wp : 0 < w) (wu : w ≤ u)
    (qlo : 2^(4*u) ≤ q) (qlt : 5*q < t) (qhi : t ≤ 6*q)
    (thi : t ≤ 2^(8*u)) (nn : n+2 ≤ 2^(8*u*w))
    (X Y : Finset (Equiv.Perm (Fin n)))
    (mass : n.factorial ≤ t.factorial * X.card)
    (full : n.factorial ≤ t.factorial * Y.card)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, t ≤ ulam_lcs n x y) :
    ∃ F ∈ ({X,Y} : Finset (Finset (Equiv.Perm (Fin n)))),
      ∃ I : Finset (Fin n), I.card = q ∧ ∃ a : Equiv.Perm (Fin n),
        F.card < (2^20*u)^(512*w*q) * (F.filter (fun x =>
          ∀ i ∈ I, ∀ j ∈ I, (UBound.pos x i < UBound.pos x j ↔
            UBound.pos a i < UBound.pos a j))).card := by
  classical
  have qp : 0 < q := lt_of_lt_of_le (by positivity) qlo
  have up : 0 < u := by omega
  have np : 0 < n := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.factorial_pos n).trans_le mass))
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.factorial_pos n).trans_le full))
    have le : ulam_lcs n x y ≤ n := by
      apply Finset.sup_le
      intro A _
      simpa using Finset.card_le_univ A
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) qlt) ((cross x hx y hy).trans le)
  have bp : 0 < ((2:ℝ)^u)⁻¹ := by positivity
  have bs : ((2:ℝ)^u)⁻¹ ≤ 1/20000 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (20000:ℝ) ≤ 2^64)
      (pow_le_pow_right₀ (by norm_num) hu)
  obtain ⟨lo,hi,gain⟩ := UFrequent.gain hu wp nn
  obtain ⟨pp,pu,sm⟩ := UFrequent.rare up qp wp lo
  by_contra no
  have low (F : Finset (Equiv.Perm (Fin n))) (hF : F ∈ ({X,Y} : Finset _))
      (I : Finset (Fin n)) (sz : I.card = q) (a : Equiv.Perm (Fin n)) :
      ((F.filter (fun x => ∀ i ∈ I, ∀ j ∈ I, (UBound.pos x i < UBound.pos x j ↔
        UBound.pos a i < UBound.pos a j))).card : ℝ) ≤
        ((2^20*(u:ℝ))^(512*w*q))⁻¹ * F.card := by
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (le_of_not_gt fun h => no ⟨F,hF,I,sz,a,h⟩)
  obtain ⟨x,hx,y,hy,short⟩ := ulam_two_sided_loss np rfl qp rfl (UFrequent.volume hu qlo)
    bp bs (UFrequent.cost hu qlo wu nn) lo hi gain pp pu sm X Y
    (UFrequent.mass qhi thi X mass) (UFrequent.mass qhi thi Y full)
    (low X (by simp)) (low Y (by simp))
  have := cross x hx y hy
  omega
