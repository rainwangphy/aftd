import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamConditionedShifts
import AFTD.Kb.Tcs.UlamCouplingExpansion
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamShortExterior
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveSqrt
import AFTD.Kb.Tcs.UlamAmbientFibre

/-!
# ulam_two_sided_loss

Topic: combinatorics   Node: f02e701e2738

Provenance: helper lemma. IN-3823, OP-4544. Helper for the proposed polynomial range of arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/coupling.md Sections 1–5.

Take two families X,Y on n positive labels with at least n!/2^J rows each. In either family no fixed order on any q labels occurs with frequency greater than p. Put N=(n+2)^6 and K=256(J+1). Under the numerical tests in the statement for shift count D, error b and exponent s, with q²≥2^20(J+1) and 16 binom(K,q) p^(2/s−1)≤1, there is a pair across X and Y whose longest common subsequence has length at most 2D+3q.
-/

set_option maxHeartbeats 1200000
namespace UComb
open Finset UBound

-- The order and sorted priorities recover a tuple, as in the one-sided proof.
private def marked_order {n N : ℕ} (a : Word n) (T : Pool n) (y : Fin n → ZMod N) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → (y i).val < (y j).val

private lemma marked_inj {n N : ℕ} {a : Word n} {T : Pool n} {y : Fin n → ZMod N}
    (ord : marked_order a T y) : Set.InjOn y (T : Set (Fin n)) := by
  intro i hi j hj eq
  have e : (y i).val = (y j).val := by rw [eq]
  rcases lt_trichotomy (pos a i) (pos a j) with lt|same|gt
  · exact ((ord i hi j hj lt).ne e).elim
  · exact pos_inj a same
  exact ((ord j hj i hi gt).ne e.symm).elim

-- At a first strict discrepancy, the smaller value already appeared earlier.
private lemma marked_read {n N : ℕ} {a : Word n} {T : Pool n} {y z : Fin n → ZMod N}
    (oy : marked_order a T y) (oz : marked_order a T z) (eq : T.image y = T.image z)
    (i : Fin n) (hi : i ∈ T) : (z i).val ≤ (y i).val := by
  by_contra! bad
  let D := T.filter fun j => (y j).val < (z j).val
  have ne : D.Nonempty := ⟨i,mem_filter.mpr ⟨hi,bad⟩⟩
  obtain ⟨k,hk,first⟩ := D.exists_min_image (pos a) ne
  obtain ⟨kt,lt⟩ := mem_filter.mp hk
  have mem : y k ∈ T.image z := by rw [← eq]; exact mem_image_of_mem y kt
  obtain ⟨j,jt,e⟩ := mem_image.mp mem
  have less : (z j).val < (z k).val := by rw [e]; exact lt
  have earlier : pos a j < pos a k := by
    rcases lt_trichotomy (pos a j) (pos a k) with h|h|h
    · exact h
    · exact (less.ne (congrArg (fun x => (z x).val) (pos_inj a h))).elim
    exact (less.asymm (oz k kt j jt h)).elim
  have gap : (y j).val < (z j).val := by rw [e]; exact oy j jt k kt earlier
  exact earlier.not_ge (first j (mem_filter.mpr ⟨jt,gap⟩))

private lemma marked_price {N m q : ℕ} [NeZero N] (qp : 0 < q) (cost : 9*m*40 ≤ q*q)
    (c : ℝ) (hc : 0 ≤ c) :
    ((m.choose q * N.choose q : ℕ) : ℝ) * (c * (5/(N : ℝ))^q) ≤ c/8 := by
  have eight : 8 ≤ (8 : ℕ)^q := by
    simpa using Nat.pow_le_pow_right (show 0 < (8 : ℕ) by decide) (show 1 ≤ q from qp)
  have price : m.choose q * (5^q*8) ≤ q.factorial := by
    calc
      _ ≤ m.choose q * (5^q*8^q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ eight)
      _ = m.choose q * 40^q := by rw [← mul_pow]; norm_num
      _ ≤ _ := UGrow.price cost
  have bound : m.choose q * N.choose q * 5^q * 8 ≤ N^q := by
    calc
      _ = (m.choose q * (5^q*8)) * N.choose q := by ring
      _ ≤ q.factorial * N.choose q := Nat.mul_le_mul_right _ price
      _ ≤ _ := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow _ _
  have np : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have base : ((m.choose q * N.choose q : ℕ) : ℝ) * (5/(N : ℝ))^q ≤ 1/8 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos np q) (by norm_num), one_mul]
    exact_mod_cast bound
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left base hc).trans_eq (by ring)

-- A joint law only needs a bound on each fixed fibre, with no independence assumption.
lemma marked {n N q K : ℕ} [NeZero N] (qp : 0 < q) (small : 4096*K ≤ q^2)
    (a : Word n) (S : Pool n) (sz : S.card ≤ K)
    (R : (Fin n → ZMod N) → Pool n) (W : (Fin n → ZMod N) → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (Y : Finset (Fin n → ZMod N))
    (mass : ∀ T ⊆ S, T.card = q → ∀ Z ⊆ Y,
      (∀ y ∈ Z, ∀ i ∈ T, i ∉ R y) →
      (∀ y ∈ Z, ∀ z ∈ Z, ∀ i ∈ T, y i = z i) →
      (∑ y ∈ Z, W y) ≤ c * (5/(N : ℝ))^q)
    (bad : ∀ y ∈ Y, ∃ T ⊆ S, T.card = q ∧ (∀ i ∈ T, i ∉ R y) ∧
      ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → (y i).val < (y j).val) :
    (∑ y ∈ Y, W y) ≤ c/8 := by
  classical
  have pick (y : Fin n → ZMod N) :
      ∃ T : Pool n, y ∈ Y → T ⊆ S ∧ T.card = q ∧
        (∀ i ∈ T, i ∉ R y) ∧ marked_order a T y := by
    by_cases hy : y ∈ Y
    · obtain ⟨T,ts,tq,unmarked,ord⟩ := bad y hy
      exact ⟨T,fun _ => ⟨ts,tq,unmarked,ord⟩⟩
    exact ⟨∅,fun h => (hy h).elim⟩
  choose T good using pick
  let labels := S.powersetCard q ×ˢ (univ : Finset (ZMod N)).powersetCard q
  let key (y : Fin n → ZMod N) := (T y,(T y).image y)
  have into (y) (hy : y ∈ Y) : key y ∈ labels := by
    obtain ⟨ts,tq,_,ord⟩ := good y hy
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨ts,tq⟩,
      mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
    exact (card_image_of_injOn (marked_inj ord)).trans tq
  have fixed (P) (hP : P ∈ labels) :
      (∑ y ∈ Y with key y = P, W y) ≤ c * (5/(N : ℝ))^q := by
    obtain ⟨ts,tq⟩ := mem_powersetCard.mp (mem_product.mp hP).1
    have info (y) (hy : y ∈ Y ∧ key y = P) :
        P.1.image y = P.2 ∧ marked_order a P.1 y := by
      have eq : T y = P.1 := congrArg Prod.fst hy.2
      rw [← eq]
      exact ⟨congrArg Prod.snd hy.2, (good y hy.1).2.2.2⟩
    refine mass P.1 ts tq _ (filter_subset _ _) ?_ ?_
    · intro y hy
      have eq : T y = P.1 := congrArg Prod.fst (mem_filter.mp hy).2
      rw [← eq]
      exact (good y (mem_filter.mp hy).1).2.2.1
    intro y hy z hz i hi
    obtain ⟨iy,oy⟩ := info y (mem_filter.mp hy)
    obtain ⟨iz,oz⟩ := info z (mem_filter.mp hz)
    exact ZMod.val_injective N (le_antisymm (marked_read oz oy (iz.trans iy.symm) i hi)
      (marked_read oy oz (iy.trans iz.symm) i hi))
  calc
    _ = ∑ P ∈ labels, ∑ y ∈ Y with key y = P, W y :=
      (sum_fiberwise_of_maps_to into W).symm
    _ ≤ ∑ _P ∈ labels, c * (5/(N : ℝ))^q := sum_le_sum fixed
    _ ≤ _ := by
      unfold labels
      rw [sum_const,nsmul_eq_mul,card_product,card_powersetCard,card_powersetCard,
        card_univ,ZMod.card]
      refine marked_price qp ?_ c hc
      rw [sq] at small
      omega

private lemma encode_desc {N n : ℕ} [NeZero N] (le : n ≤ N) (small : 4*n^2 ≤ N) :
    3*N^n ≤ 4*N.descFactorial n := by
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nr : (n : ℝ) ≤ N := by exact_mod_cast le
  have sm : 4*(n : ℝ)^2 ≤ N := by exact_mod_cast small
  have low : -2 ≤ -(n : ℝ)/N := by
    rw [le_div_iff₀ np]
    linarith only [nr, np]
  have frac : (3 : ℝ)/4 ≤ 1 + (n : ℝ)*(-(n : ℝ)/N) := by
    have neg : -(1 : ℝ)/4 ≤ (n : ℝ)*(-(n : ℝ)/N) := by
      rw [← mul_div_assoc, le_div_iff₀ np]
      linarith only [sm]
    linarith only [neg]
  have iden : (1 + -(n : ℝ)/N) * N = (N : ℝ) - n := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ np.ne', sub_eq_add_neg]
  have mult := mul_le_mul_of_nonneg_right (frac.trans (one_add_mul_le_pow low n))
    (pow_nonneg np.le n)
  rw [← mul_pow, iden] at mult
  have weak : (N-n)^n ≤ N.descFactorial n :=
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ N) n) n).trans
      (Nat.pow_sub_le_descFactorial N n)
  have wr : (((N-n : ℕ) : ℝ)^n) ≤ (N.descFactorial n : ℝ) := by exact_mod_cast weak
  rw [Nat.cast_sub le] at wr
  have res : 3*(N : ℝ)^n ≤ 4*(N.descFactorial n : ℝ) := by linarith only [mult, wr]
  exact_mod_cast res

private lemma encode_family {N n : ℕ} [NeZero N] (le : n ≤ N)
    (F : Fam n) (fn : F.Nonempty) :
    ∃ (E : Finset (Fin n → ZMod N)) (a : (Fin n → ZMod N) → Word n),
      F.card * N.choose n ≤ E.card ∧
      ∀ x ∈ E, a x ∈ F ∧ ∀ i j, pos (a x) i < pos (a x) j →
        (x i).val < (x j).val := by
  have common : ∀ a ∈ F, Same a (Equiv.refl _) (∅ : Pool n) := by
    intro a _ i hi
    exact (notMem_empty i hi).elim
  obtain ⟨_, E, a, size, good⟩ := UFibre.strict (N := N) (n := n) (t := 0) (d := n)
    (by omega) le ∅ rfl (fun i => i)
    (fun j => ⟨j, notMem_empty _, rfl⟩) (fun _ _ _ _ eq => eq) (Equiv.refl _) F fn common
  rw [Nat.choose_zero_right, one_mul] at size
  refine ⟨E, a, size, ?_⟩
  intro x hx
  obtain ⟨mem, _, ord⟩ := good x hx
  exact ⟨mem, fun i j => ord i (notMem_empty _) j (notMem_empty _)⟩

-- Every word can be encoded by at most one tuple per n-set of priorities.
private lemma encode_cap {N n : ℕ} [NeZero N] (F : Fam n)
    (E : Finset (Fin n → ZMod N)) (a : (Fin n → ZMod N) → Word n)
    (good : ∀ x ∈ E, a x ∈ F ∧ ∀ i j, pos (a x) i < pos (a x) j →
      (x i).val < (x j).val) :
    E.card ≤ F.card * N.choose n := by
  classical
  let labels := F ×ˢ (univ : Finset (ZMod N)).powersetCard n
  let key (x : Fin n → ZMod N) := (a x, univ.image x)
  have ord (x) (hx : x ∈ E) : marked_order (a x) univ x :=
    fun i _ j _ => (good x hx).2 i j
  have into (x) (hx : x ∈ E) : key x ∈ labels := by
    refine mem_product.mpr ⟨(good x hx).1,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
    exact (card_image_of_injOn (marked_inj (ord x hx))).trans (by rw [card_univ,Fintype.card_fin])
  have inj : Set.InjOn key (E : Set (Fin n → ZMod N)) := by
    intro x hx y hy eq
    have aw : a x = a y := congrArg Prod.fst eq
    have img : univ.image x = univ.image y := congrArg Prod.snd eq
    have ox := ord x hx
    have oy : marked_order (a x) univ y := by rw [aw]; exact ord y hy
    funext i
    exact ZMod.val_injective N (le_antisymm (marked_read oy ox img.symm i (mem_univ _))
      (marked_read ox oy img i (mem_univ _)))
  calc
    _ ≤ labels.card := card_le_card_of_injOn key (fun x hx => into x hx) inj
    _ = _ := by
      unfold labels
      rw [card_product,card_powersetCard,card_univ,ZMod.card]

lemma encode {n N J q : ℕ} [NeZero N] {p : ℝ}
    (nn : N = (n+2)^6) (pp : 0 < p) (X : Fam n) (mass : n.factorial ≤ 2^J*X.card)
    (spread : ∀ T : Pool n, T.card = q → ∀ b : Word n,
      ((X.filter (fun w => ∀ i ∈ T, ∀ j ∈ T,
        (pos w i < pos w j ↔ pos b i < pos b j))).card:ℝ) ≤ p*X.card) :
    ∃ (A : Finset (Fin n → ZMod N)) (a : (Fin n → ZMod N) → Word n),
      A.Nonempty ∧ Real.log ((N:ℝ)^n/A.card) ≤ J+1 ∧
      (∀ x ∈ A, a x ∈ X ∧ ∀ i j, pos (a x) i < pos (a x) j → (x i).val < (x j).val) ∧
      (∀ T : Pool n, T.card = q → ∀ b : Word n,
        ((A.filter (fun x => ∀ i ∈ T, ∀ j ∈ T,
          (pos (a x) i < pos (a x) j ↔ pos b i < pos b j))).card:ℝ) ≤ p*A.card) := by
  have le : n ≤ N := by
    have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ 6 by decide)
    rw [pow_one] at h
    omega
  have small : 4*n^2 ≤ N := by
    calc
      _ ≤ 4*(n+2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (n+2)^4*(n+2)^2 := Nat.mul_le_mul_right _
        ((show 4 ≤ (2 : ℕ)^4 by decide).trans (Nat.pow_le_pow_left (by omega) _))
      _ = N := by rw [← pow_add, nn]
  have desc := encode_desc le small
  have np : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have fp := Nat.factorial_pos n
  have xn : X.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (fp.trans_le mass))
  obtain ⟨A, a, ax, goodA⟩ := encode_family le X xn
  have am : N.descFactorial n ≤ 2^J*A.card := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    refine (Nat.mul_le_mul_right (N.choose n) mass).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ax
  have lowA : N^n ≤ 2^(J+1)*A.card := by
    rw [pow_succ', mul_assoc]
    omega
  have ap : 0 < A.card := Nat.pos_of_mul_pos_left ((pow_pos np n).trans_le lowA)
  have nr : 0 < (N : ℝ) := by exact_mod_cast np
  refine ⟨A, a, card_pos.mp ap, ?_, goodA, ?_⟩
  · have ar : 0 < (A.card : ℝ) := by exact_mod_cast ap
    have logbound : (N : ℝ)^n / A.card ≤ (2 : ℝ)^(J+1) := by
      rw [div_le_iff₀ ar]
      exact_mod_cast lowA
    refine (Real.log_le_log (div_pos (pow_pos nr n) ar) logbound).trans ?_
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    have logtwo : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) logtwo
  · intro T tq b
    let F := X.filter (fun w => ∀ i ∈ T, ∀ j ∈ T,
      (pos w i < pos w j ↔ pos b i < pos b j))
    let E := A.filter (fun x => ∀ i ∈ T, ∀ j ∈ T,
      (pos (a x) i < pos (a x) j ↔ pos b i < pos b j))
    have cap : E.card ≤ F.card * N.choose n := by
      apply encode_cap F E a
      intro x hx
      obtain ⟨ha,same⟩ := mem_filter.mp hx
      exact ⟨mem_filter.mpr ⟨(goodA x ha).1,same⟩,(goodA x ha).2⟩
    have bd : (F.card : ℝ) ≤ p * X.card := spread T tq b
    calc
      (E.card : ℝ) ≤ F.card * (N.choose n : ℝ) := by exact_mod_cast cap
      _ ≤ (p * X.card) * (N.choose n : ℝ) :=
        mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg _)
      _ = p * (X.card * (N.choose n : ℝ)) := mul_assoc _ _ _
      _ ≤ p * A.card := mul_le_mul_of_nonneg_left (by exact_mod_cast ax) pp.le

end UComb

section

namespace UBoth
open Finset UBound
open scoped Classical

-- A shared index pays for two events. After squaring each one-sided
-- norm, the spread hypothesis supplies the extra power 2/s - 1.
private lemma flag_square {s p a : ℝ} (hs : 0 < s) (hi : s < 2)
    (ha : 0 ≤ a) (bound : a ≤ p) :
    (a ^ (1/s))^2 ≤ a * p^(2/s-1) := by
  have gain : 0 < 2/s-1 := sub_pos.mpr ((one_lt_div hs).mpr hi)
  rw [← Real.rpow_two, ← Real.rpow_mul ha, show 1/s*2 = 1+(2/s-1) by ring,
    Real.rpow_one_add' ha (by linarith only [gain])]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha bound gain.le) ha

private lemma flag_incidence {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : α → ℝ} {m : ℕ} (pn : ∀ x, 0 ≤ P x) (pt : ∑ x, P x = 1)
    (C : α → Finset ι) (cap : ∀ x, (C x).card ≤ m) :
    (∑ i : ι, ∑ x with i ∈ C x, P x) ≤ (m : ℝ) := by
  calc
    _ = ∑ x, ∑ i : ι, if i ∈ C x then P x else 0 := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ x, (m : ℝ) * P x := by
      refine sum_le_sum fun x _ => ?_
      rw [Fintype.sum_ite_mem (C x) (fun _ => P x), sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap x) (pn x)
    _ = _ := by rw [← mul_sum, pt, mul_one]

private lemma flag_joint {α β ι : Type} [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s p : ℝ} {m : ℕ} {P : α → ℝ} {Q : β → ℝ} {L : α → β → ℝ}
    (hs : 0 < s) (hi : s < 2) (pp : 0 < p) (small : 16*(m:ℝ)*p^(2/s-1) ≤ 1)
    (pn : ∀ x, 0 ≤ P x) (qn : ∀ y, 0 ≤ Q y) (ln : ∀ x y, 0 ≤ L x y)
    (pt : ∑ x, P x = 1) (qt : ∑ y, Q y = 1) (hc : UHyper.HC P Q L s)
    (C : α → Finset ι) (D : β → Finset ι)
    (cap : ∀ x, (C x).card ≤ m) (dap : ∀ y, (D y).card ≤ m)
    (left : ∀ i : ι, (∑ x with i ∈ C x, P x) ≤ p)
    (right : ∀ i : ι, (∑ y with i ∈ D y, Q y) ≤ p)
    (E : Finset (α × β)) (bad : ∀ z ∈ E, ∃ i, i ∈ C z.1 ∧ i ∈ D z.2) :
    (∑ z ∈ E, L z.1 z.2) ≤ 1/16 := by
  let U (i : ι) := univ.filter fun x => i ∈ C x
  let V (i : ι) := univ.filter fun y => i ∈ D y
  let a (i : ι) := ∑ x ∈ U i, P x
  let b (i : ι) := ∑ y ∈ V i, Q y
  have totalA : (∑ i, a i) ≤ (m:ℝ) := flag_incidence pn pt C cap
  have totalB : (∑ i, b i) ≤ (m:ℝ) := flag_incidence qn qt D dap
  have point (i : ι) : (∑ x ∈ U i, ∑ y ∈ V i, L x y) ≤
      (a i + b i) * p^(2/s-1) / 2 := by
    have an : 0 ≤ a i := sum_nonneg fun x _ => pn x
    have bn : 0 ≤ b i := sum_nonneg fun y _ => qn y
    refine le_trans (UHyper.events hc hs (U i) (V i)) ?_
    change (a i)^(1/s) * (b i)^(1/s) ≤ _
    linarith only [flag_square hs hi an (left i), flag_square hs hi bn (right i),
      sq_nonneg ((a i)^(1/s) - (b i)^(1/s))]
  have pick (z : α × β) : ∃ i, z ∈ E → i ∈ C z.1 ∧ i ∈ D z.2 := by
    by_cases hz : z ∈ E
    · obtain ⟨i,h⟩ := bad z hz
      exact ⟨i,fun _ => h⟩
    exact ⟨Classical.arbitrary ι,fun e => (hz e).elim⟩
  choose tag good using pick
  have into (z) (_ : z ∈ E) : tag z ∈ (univ : Finset ι) := mem_univ _
  calc
    _ = ∑ i : ι, ∑ z ∈ E with tag z = i, L z.1 z.2 :=
      (sum_fiberwise_of_maps_to into (fun z => L z.1 z.2)).symm
    _ ≤ ∑ i, ∑ x ∈ U i, ∑ y ∈ V i, L x y := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_product']
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => ln z.1 z.2)
      intro z hz
      obtain ⟨ze,eq⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := good z ze
      rw [eq] at l r
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,l⟩,mem_filter.mpr ⟨mem_univ _,r⟩⟩
    _ ≤ ∑ i, (a i + b i) * p^(2/s-1) / 2 := sum_le_sum fun i _ => point i
    _ = ((∑ i, a i) + (∑ i, b i)) * p^(2/s-1) / 2 := by
      rw [← sum_div, ← sum_mul, sum_add_distrib]
    _ ≤ _ := by
      have pair := mul_le_mul_of_nonneg_right (add_le_add totalA totalB)
        (Real.rpow_nonneg pp.le (2/s-1))
      linarith only [pair,small]

-- Encode an order on I by its class of extensions to all n labels.
private noncomputable def flag_code {n : ℕ} (a : Word n) (I : Pool n) :
    Pool n × Finset (Word n) :=
  (I, univ.filter fun b => Same b a I)

private noncomputable def flag_keys {n : ℕ} (K q : ℕ) (a : Word n) (S : Pool n) :
    Finset (Pool n × Finset (Word n)) :=
  if S.card ≤ K then (S.powersetCard q).image (flag_code a) else ∅

private lemma flag_count {n : ℕ} (K q : ℕ) (a : Word n) (S : Pool n) :
    (flag_keys K q a S).card ≤ K.choose q := by
  unfold flag_keys
  split
  next h =>
    refine card_image_le.trans ?_
    rw [card_powersetCard]
    exact Nat.choose_le_choose q h
  simp

private lemma flag_spec {n K q : ℕ} {a : Word n} {S : Pool n}
    {i : Pool n × Finset (Word n)} (mem : i ∈ flag_keys K q a S) :
    i.1.card = q ∧ i.2 = univ.filter fun b => Same b a i.1 := by
  have le : S.card ≤ K := by
    by_contra h
    simp [flag_keys,h] at mem
  rw [flag_keys,if_pos le] at mem
  obtain ⟨I,hi,rfl⟩ := mem_image.mp mem
  exact ⟨(mem_powersetCard.mp hi).2,rfl⟩

private lemma flag_order_bound {α : Type} [Fintype α] {n q : ℕ} {P : α → ℝ} {p : ℝ}
    (pn : ∀ x, 0 ≤ P x) (pp : 0 < p) (K : ℕ) (A : α → Word n) (S : α → Pool n)
    (spread : ∀ I : Pool n, I.card = q → ∀ a : Word n, (∑ x with Same (A x) a I, P x) ≤ p)
    (i : Pool n × Finset (Word n)) :
    (∑ x with i ∈ flag_keys K q (A x) (S x), P x) ≤ p := by
  let H := univ.filter fun x => i ∈ flag_keys K q (A x) (S x)
  change (∑ x ∈ H, P x) ≤ p
  by_cases ne : H.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]
    exact pp.le
  obtain ⟨y,hy⟩ := ne
  obtain ⟨size,ord⟩ := flag_spec (mem_filter.mp hy).2
  refine le_trans ?_ (spread i.1 size (A y))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => pn x)
  intro x hx
  have mem : A x ∈ i.2 := by
    rw [(flag_spec (mem_filter.mp hx).2).2]
    exact mem_filter.mpr ⟨mem_univ _,Same.refl _ _⟩
  rw [ord] at mem
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩

lemma simul {n q K : ℕ} {s p : ℝ} {α β : Type} [Fintype α] [Fintype β]
    {P : α → ℝ} {Q : β → ℝ} {L : α → β → ℝ}
    (lo : 1 < s) (hi : s < 2) (pp : 0 < p)
    (small : 16*(K.choose q : ℝ)*p^(2/s-1) ≤ 1)
    (pn : ∀ x, 0 ≤ P x) (qn : ∀ y, 0 ≤ Q y) (ln : ∀ x y, 0 ≤ L x y)
    (pt : ∑ x, P x = 1) (qt : ∑ y, Q y = 1) (hc : UHyper.HC P Q L s)
    (A : α → Word n) (B : β → Word n) (S : α → Pool n) (T : β → Pool n)
    (left : ∀ I : Pool n, I.card = q → ∀ a : Word n, (∑ x with Same (A x) a I, P x) ≤ p)
    (right : ∀ I : Pool n, I.card = q → ∀ a : Word n, (∑ y with Same (B y) a I, Q y) ≤ p)
    (E : Finset (α × β)) (bad : ∀ z ∈ E, (S z.1).card ≤ K ∧ (T z.2).card ≤ K ∧
      ∃ I ⊆ S z.1 ∩ T z.2, I.card = q ∧ Same (A z.1) (B z.2) I) :
    (∑ z ∈ E, L z.1 z.2) ≤ 1/16 := by
  refine flag_joint (zero_lt_one.trans lo) hi pp small pn qn ln pt qt hc
    (fun x => flag_keys K q (A x) (S x)) (fun y => flag_keys K q (B y) (T y))
    (fun x => flag_count K q _ _) (fun y => flag_count K q _ _)
    (flag_order_bound pn pp K A S left) (flag_order_bound qn pp K B T right) E ?_
  intro z hz
  obtain ⟨sl,tl,I,sub,sz,ord⟩ := bad z hz
  have eq : flag_code (A z.1) I = flag_code (B z.2) I := by
    unfold flag_code
    refine congrArg (fun D : Finset (Word n) => (I,D)) ?_
    exact filter_congr fun c _ => ⟨fun h => h.trans ord,fun h => h.trans ord.symm⟩
  refine ⟨flag_code (A z.1) I, ?_, ?_⟩
  · rw [flag_keys,if_pos sl]
    exact mem_image_of_mem _ (mem_powersetCard.mpr ⟨sub.trans inter_subset_left,sz⟩)
  · rw [eq,flag_keys,if_pos tl]
    exact mem_image_of_mem _ (mem_powersetCard.mpr ⟨sub.trans inter_subset_right,sz⟩)

end UBoth
end


namespace UJoin
open UPath UBound Finset
open scoped Classical
variable {n N q K J D : ℕ} [NeZero N]

def Hit (q : ℕ) (a : Word n) (S T : Pool n) (y : Row n N) : Prop :=
  ∃ I ⊆ S, I.card = q ∧ (∀ i ∈ I, i ∉ T) ∧
    ∀ i ∈ I, ∀ j ∈ I, pos a i < pos a j → (y i).val < (y j).val

def Bad (q K : ℕ) (X E : Finset (Row n N)) (a : Row n N → Word n)
    (S T : Row n N → Pool n) (x y : Row n N) : Prop :=
  x ∉ X ∨ x ∈ E ∨ K < (S x).card ∨ Hit q (a x) (S x) (T y) y

def Double (q K : ℕ) (a c : Row n N → Word n) (S T : Row n N → Pool n)
    (x y : Row n N) : Prop :=
  (S x).card ≤ K ∧ (T y).card ≤ K ∧ ∃ I ⊆ S x ∩ T y, I.card = q ∧ Same (a x) (c y) I

lemma spread {p : ℝ} (X : Finset (Row n N)) (xn : X.Nonempty) (a : Row n N → Word n)
    (bound : ∀ I : Pool n, I.card = q → ∀ b : Word n,
        ((X.filter (fun x => ∀ i ∈ I, ∀ j ∈ I,
          (pos (a x) i < pos (a x) j ↔ pos b i < pos b j))).card:ℝ) ≤ p*X.card) :
    ∀ I : Pool n, I.card = q → ∀ b : Word n,
      (∑ x with Same (a x) b I, uniformOn X x) ≤ p := by
  intro I sz b
  have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr xn
  have eq := usum X (fun x => if Same (a x) b I then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at eq
  rw [eq,div_le_iff₀ xp]
  refine le_trans (le_of_eq ?_) (bound I sz b)
  congr 2
  ext x
  rw [mem_filter,mem_filter]
  rfl

lemma toll (qp : 0 < q) (pay : 4096*K ≤ q^2) (kp : K=256*(J+1))
    (X E : Finset (Row n N)) (xn : X.Nonempty) (ex : 8*E.card ≤ X.card)
    (a : Row n N → Word n) (S T : Row n N → Pool n)
    (W : Row n N → Row n N → ℝ)
    (sn : (∑ x, uniformOn X x * ((S x).card:ℝ)) ≤ 18*(J+1:ℝ))
    (wn : ∀ x y, 0 ≤ W x y) (row : ∀ x, ∑ y, W x y = uniformOn X x)
    (cap : Cap S T W (uniformOn X)) :
    (∑ x, ∑ y, if Bad q K X E a S T x y then W x y else 0) ≤ 3/8 := by
  have kpos : (0:ℝ) < K := by rw [kp]; positivity
  have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr xn
  let P := uniformOn X
  have e : (∑ x, if x ∈ E then P x else 0) ≤ 1/8 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    calc
      _ ≤ ∑ _x ∈ E, (1:ℝ) / X.card := by
        refine sum_le_sum fun x _ => ?_
        unfold P uniformOn
        split <;> first | exact le_rfl | positivity
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ xp (by norm_num),one_mul,mul_comm]
        exact_mod_cast ex
  have m : (∑ x, P x * ((S x).card:ℝ)) / K ≤ 1/8 := by
    rw [div_le_div_iff₀ kpos (by norm_num), one_mul]
    have ek : (K : ℝ) = 256*(J+1 : ℝ) := by exact_mod_cast kp
    unfold P
    linarith only [sn,ek,Nat.cast_nonneg (α := ℝ) J]
  calc
    _ ≤ ∑ x, ((if x ∈ E then P x else 0) + P x * (S x).card / K + P x/8) := by
      refine sum_le_sum fun x _ => ?_
      have nn := un X x
      have all : (∑ y, if Bad q K X E a S T x y then W x y else 0) ≤ P x := by
        refine le_trans ?_ (row x).le
        refine sum_le_sum fun y _ => ?_
        split
        · exact le_rfl
        exact wn _ _
      have pn : 0 ≤ P x := nn
      have t : 0 ≤ P x * (S x).card / K := by positivity
      by_cases hx : x ∈ X
      swap
      · simpa [P,uniformOn,hx] using all
      by_cases he : x ∈ E
      · rw [if_pos he]
        linarith only [all,t,pn]
      rw [if_neg he,zero_add]
      by_cases big : K < (S x).card
      · have le : P x ≤ P x * (S x).card / K := (le_div_iff₀ kpos).mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast big.le) pn)
        linarith only [all,le,pn]
      rw [← sum_filter]
      refine le_trans ?_ (le_add_of_nonneg_left t)
      refine UComb.marked qp pay (a x) (S x) (le_of_not_gt big) T (W x) (P x) pn _ ?_ ?_
      · intro I sub sz Z _ good same
        rw [← sz]
        exact cap x I sub Z good same
      intro y hy
      have b := (mem_filter.mp hy).2
      exact ((b.resolve_left (not_not.mpr hx)).resolve_left he).resolve_left big
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div]
      have h : ∑ x, P x = 1 := unit X xn
      linarith only [e,m,h]
end UJoin


namespace UJoin
open UPath UBound Finset
open scoped Classical
variable {n N q K D : ℕ} [NeZero N]

lemma reflects (a : Word n) (y : Row n N)
    (bypos : ∀ i j, pos a i < pos a j → (y i).val < (y j).val)
    (i j : Fin n) (lt : (y i).val < (y j).val) : pos a i < pos a j := by
  rcases lt_trichotomy (pos a i) (pos a j) with h|h|h
  · exact h
  · have := pos_inj a h
    subst i
    exact (lt_irrefl _ lt).elim
  · exact (lt_asymm lt (bypos _ _ h)).elim

lemma divide (a c : Word n) (x y : Row n N)
    (S T : Pool n) (r : Fin D → ZMod N)
    (fwd : ∀ i j, pos a i < pos a j → (x i).val < (x j).val)
    (bwd : ∀ i j, pos c i < pos c j → (y i).val < (y j).val)
    (sums : ∀ i ∉ S ∪ T, ∃ u, r u = x i + y i)
    (long : 2*D+3*q < ulam_lcs n a c)
    (noL : ¬ Hit q a S T y) (noR : ¬ Hit q c T S x) :
    ∃ I ⊆ S ∩ T, I.card = q ∧ Same a c I := by
  obtain ⟨M,sub,sz,m⟩ := USeq.outer a c x y (S ∪ T) r fwd bwd sums long
  have ord : Same a c M := by
    intro i hi j hj
    refine ⟨fun lt => reflects c y bwd i j (m i hi j hj lt),fun lt => ?_⟩
    rcases lt_trichotomy (pos a i) (pos a j) with h|h|h
    · exact h
    · have := pos_inj a h
      subst i
      exact (lt_irrefl _ lt).elim
    · exact (lt_asymm (bwd _ _ lt) (m j hj i hi h)).elim
  have left : (M \ T).card < q := by
    by_contra! ge
    obtain ⟨I,hI,sz⟩ := exists_subset_card_eq ge
    have z (i) (hi : i ∈ I) := mem_sdiff.mp (hI hi)
    exact noL ⟨I,(fun i hi => (mem_union.mp (sub (z i hi).1)).resolve_right (z i hi).2),
      sz,fun i hi => (z i hi).2,fun i hi j hj => m i (z i hi).1 j (z j hj).1⟩
  have right : (M \ S).card < q := by
    by_contra! ge
    obtain ⟨I,hI,sz⟩ := exists_subset_card_eq ge
    have z (i) (hi : i ∈ I) := mem_sdiff.mp (hI hi)
    exact noR ⟨I,(fun i hi => (mem_union.mp (sub (z i hi).1)).resolve_left (z i hi).2),
      sz,fun i hi => (z i hi).2,
      fun i hi j hj lt => fwd i j ((ord i (z i hi).1 j (z j hj).1).mpr lt)⟩
  have spl : M \ (S ∩ T) ⊆ (M \ S) ∪ (M \ T) := by
    intro i hi
    simp only [mem_union,mem_sdiff,mem_inter] at *
    tauto
  have endsz := (card_le_card spl).trans (card_union_le _ _)
  have all := card_sdiff_add_card_inter M (S ∩ T)
  obtain ⟨I,hI,sz⟩ := exists_subset_card_eq (show q ≤ (M ∩ (S ∩ T)).card by omega)
  exact ⟨I,hI.trans inter_subset_right,sz,ord.mono (hI.trans inter_subset_left)⟩

lemma select {s p : ℝ} (lo : 1 < s) (hi : s < 2) (pp : 0 < p)
    (small : 16*(K.choose q : ℝ)*p^(2/s-1) ≤ 1)
    (X Y E F : Finset (Row n N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (a c : Row n N → Word n) (S T : Row n N → Pool n)
    (W : Row n N → Row n N → ℝ)
    (wn : ∀ x y, 0 ≤ W x y) (row : ∀ x, ∑ y, W x y = uniformOn X x)
    (hc : UHyper.HC (uniformOn X) (uniformOn Y) W s)
    (left : ∀ I : Pool n, I.card = q → ∀ b : Word n,
      (∑ x with Same (a x) b I, uniformOn X x) ≤ p)
    (right : ∀ I : Pool n, I.card = q → ∀ b : Word n,
      (∑ y with Same (c y) b I, uniformOn Y y) ≤ p)
    (lr : (∑ x, ∑ y, if Bad q K X E a S T x y then W x y else 0) ≤ 3/8)
    (rl : (∑ y, ∑ x, if Bad q K Y F c T S y x then W x y else 0) ≤ 3/8) :
    ∃ x y, W x y ≠ 0 ∧ ¬Bad q K X E a S T x y ∧ ¬Bad q K Y F c T S y x ∧
      ¬Double q K a c S T x y := by
  have db := UBoth.simul lo hi pp small (un X) (un Y) wn (unit X xn) (unit Y yn) hc
    a c S T left right (univ.filter fun z => Double q K a c S T z.1 z.2)
    (fun z hz => (mem_filter.mp hz).2)
  rw [sum_filter, Fintype.sum_prod_type] at db
  rw [sum_comm] at rl
  by_contra no
  have all : (∑ x, ∑ y, W x y) ≤ ∑ x, ∑ y,
        ((if Bad q K X E a S T x y then W x y else 0) +
         (if Bad q K Y F c T S y x then W x y else 0) +
         (if Double q K a c S T x y then W x y else 0)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases l : Bad q K X E a S T x y
    · rw [if_pos l]
      split_ifs <;> linarith only [wn x y]
    by_cases r : Bad q K Y F c T S y x
    · rw [if_pos r,if_neg l]
      split_ifs <;> linarith only [wn x y]
    by_cases d : Double q K a c S T x y
    · rw [if_pos d,if_neg l,if_neg r]
      linarith only [wn x y]
    have z : W x y = 0 := by
      by_contra h
      exact no ⟨x,y,h,l,r,d⟩
    simp [z]
  simp only [row, unit X xn, sum_add_distrib] at all
  linarith only [all,lr,rl,db]
end UJoin

theorem ulam_two_sided_loss {n N J D q K : ℕ} {b s p : ℝ}
    (np : 0 < n) (nn : N=(n+2)^6) (dp : 0 < D) (kp : K=256*(J+1))
    (pay : 2^20*(J+1) ≤ q^2)
    (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024))
    (lo : 1 < s) (hi : s < 2) (gain : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2)))
    (pp : 0 < p) (pu : p ≤ 1) (small : 16*(K.choose q : ℝ)*p^(2/s-1) ≤ 1)
    (X Y : Finset (Equiv.Perm (Fin n)))
    (mass : n.factorial ≤ 2^J*X.card) (full : n.factorial ≤ 2^J*Y.card)
    (left : ∀ T : Finset (Fin n), T.card = q → ∀ a : Equiv.Perm (Fin n),
      ((Finset.filter (fun x => ∀ i ∈ T, ∀ j ∈ T, (UBound.pos x i < UBound.pos x j ↔ UBound.pos a i < UBound.pos a j)) X).card:ℝ) ≤ p*X.card)
    (right : ∀ T : Finset (Fin n), T.card = q → ∀ a : Equiv.Perm (Fin n),
      ((Finset.filter (fun y => ∀ i ∈ T, ∀ j ∈ T, (UBound.pos y i < UBound.pos y j ↔ UBound.pos a i < UBound.pos a j)) Y).card:ℝ) ≤ p*Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, ulam_lcs n x y ≤ 2*D+3*q := by
  classical
  have le : n ≤ N := by
    have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ 6 by decide)
    rw [pow_one] at h
    omega
  haveI : NeZero N := ⟨by omega⟩
  have qp : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega] at pay
    norm_num at pay
  have bill : 4096*K ≤ q^2 := by rw [kp,← Nat.mul_assoc]; exact pay
  obtain ⟨A,a,an,am,ax,al⟩ := UComb.encode nn pp X mass left
  obtain ⟨C,c,cn,cm,cy,cr⟩ := UComb.encode nn pp Y full right
  obtain ⟨r,E,F,S,T,W,ex,fy,sx,ty,wn,row,col,hc,cap,revCap,good⟩ :=
    ulam_marked_coupling le dp bp bs cost lo hi gain A C an cn am cm
  have lr := UJoin.toll qp bill kp A E an ex a S T W sx wn row cap
  have rl := UJoin.toll qp bill kp C F cn fy c T S (fun y x => W x y) ty
    (fun y x => wn x y) col revCap
  obtain ⟨x,y,h,nl,nr,nd⟩ := UJoin.select lo hi pp small A C E F an cn a c S T W wn row hc
    (UJoin.spread A an a al) (UJoin.spread C cn c cr) lr rl
  unfold UJoin.Bad at nl nr
  push Not at nl nr
  obtain ⟨hx,xe,ls,noL⟩ := nl
  obtain ⟨hy,yf,rt,noR⟩ := nr
  refine ⟨a x,(ax x hx).1,c y,(cy y hy).1,?_⟩
  by_contra! long
  exact nd ⟨ls,rt,UJoin.divide _ _ _ _ _ _ r (ax x hx).2 (cy y hy).2
    (good x hx xe y hy yf h) long noL noR⟩
