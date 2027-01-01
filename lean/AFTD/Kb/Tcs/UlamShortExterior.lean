import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.Tcs.UlamConditionedShifts
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveSqrt

/-!
# ulam_short_exterior

Topic: combinatorics   Node: 1417f5084c9d

Provenance: helper lemma. IN-3823, OP-4544. Helper for the polynomial range of arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. One-sided version of the exterior comparison in state/campaigns/ulam_anticode_conjecture/coupling.md Section 7.

Let n,J,q,D be natural numbers with q²≥2^20(J+1) and D≥2^54(1+ceil(log₂(n+1))). If two families X and Y of permutations of n letters have sizes at least n! divided by 2^J and at least 3n!/4 respectively, then there are x in X and y in Y with a longest common subsequence of length at most 2D+q.
-/

set_option maxHeartbeats 1200000
section

namespace USeq
open Finset UBound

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

-- Restrict each of the marked marginals to its prescribed value.
private lemma marked_mass {n N : ℕ} [NeZero N] (T : Pool n)
    (R : Fin n → ZMod N → ℝ) (rn : ∀ i j, 0 ≤ R i j) (rt : ∀ i, ∑ j, R i j = 1)
    (ru : ∀ i ∈ T, ∀ j, R i j = 1/N) (Y : Finset (Fin n → ZMod N))
    (agree : ∀ y ∈ Y, ∀ z ∈ Y, ∀ i ∈ T, y i = z i) :
    (∑ y ∈ Y, ∏ i, R i (y i)) ≤ (1/(N : ℝ))^T.card := by
  classical
  by_cases ne : Y.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]
    exact pow_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) _
  obtain ⟨z,hz⟩ := ne
  let W (i : Fin n) (j : ZMod N) :=
    if i ∈ T then (if j = z i then R i j else 0) else R i j
  have wn (i j) : 0 ≤ W i j := by
    unfold W
    split
    · split
      · exact rn i j
      exact le_rfl
    exact rn i j
  have row (i : Fin n) : (∑ j, W i j) = if i ∈ T then (1 : ℝ)/N else 1 := by
    by_cases hi : i ∈ T
    · simp [W,hi,ru i hi]
    simp [W,hi,rt i]
  calc
    _ = ∑ y ∈ Y, ∏ i, W i (y i) := by
      refine sum_congr rfl fun y hy => prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T
      · simp only [W,if_pos hi,if_pos (agree y hy z hz i hi)]
      simp only [W,if_neg hi]
    _ ≤ ∑ y : Fin n → ZMod N, ∏ i, W i (y i) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ Y) ?_
      exact fun y _ _ => prod_nonneg fun i _ => wn i (y i)
    _ = ∏ i, ∑ j, W i j := (Fintype.prod_sum (κ := fun _ : Fin n => ZMod N) W).symm
    _ = ∏ i, (if i ∈ T then (1 : ℝ)/N else 1) := prod_congr rfl fun i _ => row i
    _ = _ := by rw [Fintype.prod_ite_mem T (fun _ => (1 : ℝ)/N), prod_const]

private lemma marked_price {N m q : ℕ} [NeZero N] (qp : 0 < q) (cost : 9*m*8 ≤ q*q) :
    ((m.choose q * N.choose q : ℕ) : ℝ) * (1/(N : ℝ))^q ≤ 1/8 := by
  have eight : 8 ≤ (8 : ℕ)^q := by
    simpa using Nat.pow_le_pow_right (show 0 < (8 : ℕ) by decide) (show 1 ≤ q from qp)
  have price : m.choose q * 8 ≤ q.factorial :=
    (Nat.mul_le_mul_left _ eight).trans (UGrow.price cost)
  have bound : m.choose q * N.choose q * 8 ≤ N^q := by
    calc
      _ = (m.choose q * 8) * N.choose q := by ring
      _ ≤ q.factorial * N.choose q := Nat.mul_le_mul_right _ price
      _ ≤ _ := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow _ _
  have np : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (pow_pos np q) (by norm_num), one_mul]
  exact_mod_cast bound

lemma marked {n N q K : ℕ} [NeZero N] (qp : 0 < q) (small : 256*K ≤ q^2)
    (a : Word n) (S : Pool n) (sz : S.card ≤ K)
    (R : Fin n → ZMod N → ℝ) (rn : ∀ i j, 0 ≤ R i j) (rt : ∀ i, ∑ j, R i j = 1)
    (ru : ∀ i ∈ S, ∀ j, R i j = 1/N)
    (Y : Finset (Fin n → ZMod N))
    (bad : ∀ y ∈ Y, ∃ T ⊆ S, T.card = q ∧
      ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → (y i).val < (y j).val) :
    (∑ y ∈ Y, ∏ i, R i (y i)) ≤ 1/8 := by
  classical
  have pick (y : Fin n → ZMod N) :
      ∃ T : Pool n, y ∈ Y → T ⊆ S ∧ T.card = q ∧ marked_order a T y := by
    by_cases hy : y ∈ Y
    · obtain ⟨T,ts,tq,ord⟩ := bad y hy
      exact ⟨T,fun _ => ⟨ts,tq,ord⟩⟩
    exact ⟨∅,fun h => (hy h).elim⟩
  choose T good using pick
  let labels := S.powersetCard q ×ˢ (univ : Finset (ZMod N)).powersetCard q
  let key (y : Fin n → ZMod N) := (T y,(T y).image y)
  have into (y) (hy : y ∈ Y) : key y ∈ labels := by
    obtain ⟨ts,tq,ord⟩ := good y hy
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨ts,tq⟩,
      mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
    exact (card_image_of_injOn (marked_inj ord)).trans tq
  have fixed (P) (hP : P ∈ labels) :
      (∑ y ∈ Y with key y = P, ∏ i, R i (y i)) ≤ (1/(N : ℝ))^q := by
    obtain ⟨ts,tq⟩ := mem_powersetCard.mp (mem_product.mp hP).1
    have info (y) (hy : y ∈ Y ∧ key y = P) :
        P.1.image y = P.2 ∧ marked_order a P.1 y := by
      have eq : T y = P.1 := congrArg Prod.fst hy.2
      rw [← eq]
      exact ⟨congrArg Prod.snd hy.2, (good y hy.1).2.2⟩
    rw [← tq]
    refine marked_mass P.1 R rn rt (fun i hi => ru i (ts hi)) _ ?_
    intro y hy z hz i hi
    obtain ⟨iy,oy⟩ := info y (mem_filter.mp hy)
    obtain ⟨iz,oz⟩ := info z (mem_filter.mp hz)
    exact ZMod.val_injective N (le_antisymm (marked_read oz oy (iz.trans iy.symm) i hi)
      (marked_read oy oz (iy.trans iz.symm) i hi))
  calc
    _ = ∑ P ∈ labels, ∑ y ∈ Y with key y = P, ∏ i, R i (y i) :=
      (sum_fiberwise_of_maps_to into (fun y => ∏ i, R i (y i))).symm
    _ ≤ ∑ _P ∈ labels, (1/(N : ℝ))^q := sum_le_sum fixed
    _ ≤ _ := by
      unfold labels
      rw [sum_const,nsmul_eq_mul,card_product,card_powersetCard,card_powersetCard,
        card_univ,ZMod.card]
      apply marked_price qp
      rw [sq] at small
      omega

end USeq

end

section

namespace USeq
open Finset UBound

-- Outside S, a common subsequence has strictly increasing sums, each with two possible lifts.
private lemma exterior {n N D : ℕ} [NeZero N] (a c : Word n) (S L : Pool n)
    (x y : Fin n → ZMod N) (r : Fin D → ZMod N)
    (fwd : ∀ i j, pos a i < pos a j → (x i).val < (x j).val)
    (bwd : ∀ i j, pos c i < pos c j → (y i).val < (y j).val)
    (meet : Same a c L) (sums : ∀ i ∉ S, ∃ u, r u = x i + y i) :
    (L \ S).card ≤ 2*D := by
  let z (i : Fin n) := (x i).val + (y i).val
  let lo := univ.image (fun u => (r u).val)
  let hi := univ.image (fun u => (r u).val+N)
  have mem (i : Fin n) (out : i ∉ S) : z i ∈ lo ∪ hi := by
    obtain ⟨u,hu⟩ := sums i out
    rcases lt_or_ge (z i) N with lt|ge
    · exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact ZMod.val_add_of_lt lt⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact (ZMod.val_add_val_of_le ge).symm⟩)
  have strict (i : Fin n) (hi : i ∈ L \ S) (j : Fin n) (hj : j ∈ L \ S)
      (ij : pos a i < pos a j) : z i < z j := by
    have less := (meet i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1).mp ij
    exact Nat.add_lt_add_of_lt_of_le (fwd i j ij) (bwd i j less).le
  have inj : Set.InjOn z ↑(L \ S) := by
    intro i hi j hj eq
    rcases lt_trichotomy (pos a i) (pos a j) with l|e|g
    · exact ((strict i hi j hj l).ne eq).elim
    · exact pos_inj a e
    · exact ((strict j hj i hi g).ne eq.symm).elim
  calc
    _ ≤ (lo ∪ hi).card :=
      card_le_card_of_injOn z (fun i h => mem i (mem_sdiff.mp h).2) inj
    _ ≤ lo.card+hi.card := card_union_le _ _
    _ ≤ D+D := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
    _ = _ := by omega

lemma outer {n N D q : ℕ} [NeZero N] (a c : Word n) (x y : Fin n → ZMod N)
    (S : Pool n) (r : Fin D → ZMod N)
    (fwd : ∀ i j, pos a i < pos a j → (x i).val < (x j).val)
    (bwd : ∀ i j, pos c i < pos c j → (y i).val < (y j).val)
    (sums : ∀ i ∉ S, ∃ u, r u = x i + y i)
    (long : 2*D+q < ulam_lcs n a c) :
    ∃ T ⊆ S, T.card = q ∧ ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → (y i).val < (y j).val := by
  obtain ⟨U,sub,sz,same⟩ := deletion a c univ
  let L : Pool n := univ \ U
  have big : 2*D+q < L.card := by
    have lim : ulam_lcs n a c ≤ n := by
      apply Finset.sup_le
      intro A _
      simpa using card_le_univ A
    unfold L
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin,sz,dist_univ]
    omega
  have bound := exterior a c S L x y r fwd bwd same sums
  have splitSize : (L \ S).card + (L ∩ S).card = L.card := card_sdiff_add_card_inter _ _
  obtain ⟨T,ts,tq⟩ := exists_subset_card_eq (show q ≤ (L ∩ S).card by omega)
  refine ⟨T,ts.trans inter_subset_right,tq,?_⟩
  intro i hi j hj lt
  exact bwd i j ((same i (mem_inter.mp (ts hi)).1 j (mem_inter.mp (ts hj)).1).mp lt)

end USeq

end

section

namespace USeq
open Finset UBound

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

lemma encode {n N J : ℕ} [NeZero N] (nn : N = (n+2)^6)
    (X Y : Fam n) (mass : n.factorial ≤ 2^J*X.card) (full : 3*n.factorial ≤ 4*Y.card) :
    ∃ (A C : Finset (Fin n → ZMod N)) (a c : (Fin n → ZMod N) → Word n),
      A.Nonempty ∧ Real.log ((N:ℝ)^n/A.card) ≤ J+1 ∧ (1:ℝ)/2 ≤ C.card*((1:ℝ)/N)^n ∧
      (∀ x ∈ A, a x ∈ X ∧ ∀ i j, pos (a x) i < pos (a x) j → (x i).val < (x j).val) ∧
      (∀ y ∈ C, c y ∈ Y ∧ ∀ i j, pos (c y) i < pos (c y) j → (y i).val < (y j).val) := by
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
  have yn : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨A, a, ax, goodA⟩ := encode_family le X xn
  obtain ⟨C, c, cy, goodC⟩ := encode_family le Y yn
  have am : N.descFactorial n ≤ 2^J*A.card := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    refine (Nat.mul_le_mul_right (N.choose n) mass).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ax
  have cm : 3*N.descFactorial n ≤ 4*C.card := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc]
    refine (Nat.mul_le_mul_right (N.choose n) full).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ cy
  have lowA : N^n ≤ 2^(J+1)*A.card := by
    rw [pow_succ', mul_assoc]
    omega
  have lowC : N^n ≤ 2*C.card := by omega
  have ap : 0 < A.card := Nat.pos_of_mul_pos_left ((pow_pos np n).trans_le lowA)
  have nr : 0 < (N : ℝ) := by exact_mod_cast np
  refine ⟨A, C, a, c, card_pos.mp ap, ?_, ?_, goodA, goodC⟩
  · have ar : 0 < (A.card : ℝ) := by exact_mod_cast ap
    have logbound : (N : ℝ)^n / A.card ≤ (2 : ℝ)^(J+1) := by
      rw [div_le_iff₀ ar]
      exact_mod_cast lowA
    refine (Real.log_le_log (div_pos (pow_pos nr n) ar) logbound).trans ?_
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    have logtwo : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) logtwo
  · rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos nr n)]
    have big : (N : ℝ)^n ≤ 2*(C.card : ℝ) := by exact_mod_cast lowC
    linarith only [big]

end USeq

end

section
namespace USeq
open Finset UBound

lemma conditional {n N D q K : ℕ} [NeZero N]
    (qp : 0 < q) (small : 256*K ≤ q^2)
    (x : Fin n → ZMod N) (a : Word n)
    (C : Finset (Fin n → ZMod N)) (c : (Fin n → ZMod N) → Word n)
    (fwd : ∀ i j, pos a i < pos a j → (x i).val < (x j).val)
    (bwd : ∀ y ∈ C, ∀ i j, pos (c y) i < pos (c y) j → (y i).val < (y j).val)
    (long : ∀ y ∈ C, 2*D+q < ulam_lcs n a (c y))
    (r : Fin D → ZMod N) (S : Pool n) (sz : S.card ≤ K)
    (R : Fin n → ZMod N → ℝ) (laws : ∀ i, Law (R i))
    (mark : ∀ i ∈ S, ∀ j, R i j = 1/N)
    (edge : ∀ i ∉ S, ∀ j, R i j ≠ 0 → ∃ h, r h = x i+j) :
    (∑ y ∈ C, ∏ i, R i (y i)) ≤ 1/8 := by
  classical
  let Y := C.filter fun y => (∏ i, R i (y i)) ≠ 0
  have eq : (∑ y ∈ C, ∏ i, R i (y i)) = ∑ y ∈ Y, ∏ i, R i (y i) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro y hy ny
    exact of_not_not fun nz => ny (mem_filter.mpr ⟨hy,nz⟩)
  rw [eq]
  apply marked qp small a S sz R (fun i => (laws i).1) (fun i => (laws i).2) mark
  intro y hy
  obtain ⟨hc,nz⟩ := mem_filter.mp hy
  exact outer a (c y) x y S r fwd (bwd y hc)
    (fun i hi => edge i hi _ (fun z => nz (prod_eq_zero (mem_univ i) z))) (long y hc)

lemma globalBound {n N K : ℕ} [NeZero N] (kp : 0 < K)
    (X C : Finset (Fin n → ZMod N)) (nx : X.Nonempty)
    (mass : (1:ℝ)/2 ≤ C.card*((1:ℝ)/N)^n)
    (S : (Fin n → ZMod N) → Pool n)
    (cost : (∑ x ∈ X, ((S x).card:ℝ)) ≤ X.card*(K:ℝ)/16)
    (Z : Finset (Fin n → ZMod N)) (bad : 8*Z.card ≤ X.card)
    (R : (Fin n → ZMod N) → Fin n → ZMod N → ℝ) (laws : ∀ x i, Law (R x i))
    (uniformC : ∀ y : Fin n → ZMod N, (∑ x ∈ X, ∏ i, R x i (y i)) =
        X.card * ((1:ℝ)/N)^n)
    (low : ∀ x ∈ X, x ∉ Z → (S x).card ≤ K → (∑ y ∈ C, ∏ i, R x i (y i)) ≤ 1/8) :
    False := by
  classical
  have kp' : (0:ℝ) < K := by exact_mod_cast kp
  have one (x : Fin n → ZMod N) : (∑ y ∈ C, ∏ i, R x i (y i)) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ C)
      (fun y _ _ => prod_nonneg fun i _ => (laws x i).1 _)) ?_
    rw [← Fintype.prod_sum (R x)]
    simp [fun i => (laws x i).2]
  have pt (x) (hx : x ∈ X) : (∑ y ∈ C, ∏ i, R x i (y i)) ≤
      1/8 + (if x ∈ Z then 1 else 0) + ((S x).card:ℝ)/K := by
    have nn : (0:ℝ) ≤ ((S x).card:ℝ)/K := by positivity
    by_cases hz : x ∈ Z
    · rw [if_pos hz]
      linarith only [nn,one x]
    rw [if_neg hz]
    rcases le_total (S x).card K with h|h
    · linarith only [nn,low x hx hz h]
    have b : (1:ℝ) ≤ ((S x).card:ℝ)/K := by
      rw [le_div_iff₀ kp',one_mul]
      exact_mod_cast h
    linarith only [b,one x]
  have u := sum_le_sum pt
  rw [sum_comm] at u
  simp only [uniformC,sum_const,nsmul_eq_mul,sum_add_distrib,← sum_div] at u
  have flags : (∑ x ∈ X, if x ∈ Z then (1:ℝ) else 0) ≤ (X.card:ℝ)/8 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (by norm_num : (0:ℝ)<8),
      mul_comm]
    have h : (X.filter fun x => x ∈ Z).card ≤ Z.card :=
      card_le_card fun x hx => (mem_filter.mp hx).2
    exact_mod_cast (Nat.mul_le_mul_left 8 h).trans bad
  have fee : (∑ x ∈ X, ((S x).card:ℝ))/(K:ℝ) ≤ X.card/16 := by
    rw [div_le_iff₀ kp']
    linarith only [cost]
  have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr nx
  linarith only [u,flags,fee,xp,mul_le_mul_of_nonneg_left mass xp.le]

end USeq

end

open Finset UBound

theorem ulam_short_exterior {n J q D : ℕ}
    (pay : 2^20*(J+1) ≤ q^2) (large : 2^54*(1+Nat.clog 2 (n+1)) ≤ D)
    (X Y : Finset (Equiv.Perm (Fin n)))
    (mass : n.factorial ≤ 2^J*X.card) (full : 3*n.factorial ≤ 4*Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, ulam_lcs n x y ≤ 2*D+q := by
  classical
  by_contra! no
  let N := (n+2)^6
  haveI : NeZero N := ⟨by unfold N; positivity⟩
  obtain ⟨A,C,a,c,na,lt,high,ha,hc⟩ :=
    USeq.encode (N:=N) rfl X Y mass full
  obtain ⟨r,S,Z,R,zb,bill,laws,marg,marks,edge⟩ :=
    ulam_conditioned_shifts rfl large A na lt
  have qp : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h] at pay; simp at pay
  have small : 256*(256*(J+1)) ≤ q^2 := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide : 256*256 ≤ 2^20)).trans pay
  refine USeq.globalBound (by positivity) A C na high S bill Z zb R laws marg ?_
  intro x hx hz low
  exact USeq.conditional qp small x (a x) C c (ha x hx).2 (fun y hy => (hc y hy).2)
    (fun y hy => no _ (ha x hx).1 _ (hc y hy).1) r (S x) low (R x) (laws x)
    (marks x) (edge x hx hz)
