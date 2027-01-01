import AFTD.Prelude
import AFTD.Kb.Tcs.F3HyperplaneMomentBound
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_line_count_compress

Topic: combinatorics   Node: 9b4d221c6c91

Provenance: helper lemma. AFTD proof of OP-4857, arXiv:2612.49715, Conjecture 1.1.

Every ternary point set S with at most 3^d points has a set of the same size in ternary dimension d with at least as many lines.
-/

namespace TriF
open Finset
variable {n : ℕ}

theorem zz3 (i : ZMod 3) : i + i + i = 0 := by
  revert i
  decide

theorem tr_image {d : ℕ} {A B C : Finset (V n)} {f g l : V n → V d}
    (hf : Set.InjOn f A) (hg : Set.InjOn g B) (hl : Set.InjOn l C)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, f x + g y + l z = 0 ↔ x+y+z=0) :
    tr (A.image f) (B.image g) (C.image l) = tr A B C := by
  unfold tr
  rw [sum_image hf]
  refine sum_congr rfl ?_
  intro x hx
  rw [sum_image hg]
  refine sum_congr rfl ?_
  intro y hy
  rw [sum_image hl]
  refine sum_congr rfl ?_
  intro z hz
  simp only [h x hx y hy z hz]

theorem flatten (S : Finset (V (n+1))) {v : V (n+1)} (hv : v ≠ 0) (i : ZMod 3) :
    ∃ A : Finset (V n), A.card = (fiber S v i).card ∧ wt A = wt (fiber S v i) := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! H
    exact hv (funext H)
  let p : V (n+1) → V n := fun x k => x (j.succAbove k)
  have hp (x : V (n+1)) (hx : dot v x = 0) (he : p x = 0) : x = 0 := by
    have hk : ∀ k : Fin n, x (j.succAbove k) = 0 := fun k => congrFun he k
    unfold dot at hx
    rw [Fin.sum_univ_succAbove _ j] at hx
    simp only [hk, mul_zero, sum_const_zero, add_zero] at hx
    exact funext ((Fin.forall_iff_succAbove j).mpr ⟨(mul_eq_zero.mp hx).resolve_left hj,hk⟩)
  have hd (x) (hx : x ∈ fiber S v i) : dot v x = i := (mem_filter.mp hx).2
  have ht (x) (hx : x ∈ fiber S v i) (y) (hy : y ∈ fiber S v i)
      (z) (hz : z ∈ fiber S v i) : p x + p y + p z = 0 ↔ x+y+z = 0 := by
    change p (x+y+z) = 0 ↔ _
    constructor
    · exact hp _ (by rw [dot_add, dot_add, hd x hx, hd y hy, hd z hz, zz3])
    · intro e
      rw [e]
      rfl
  have hi : Set.InjOn p (fiber S v i) := by
    intro x hx y hy he
    have ht' := (ht x hx y hy y hy).mp (by rw [he]; funext k; exact zz3 _)
    have hy' : y + y + y = 0 := by funext k; exact zz3 _
    exact add_right_cancel (add_right_cancel (ht'.trans hy'.symm))
  exact ⟨_, card_image_of_injOn hi, tr_image hi hi hi ht⟩

theorem fiber_cap (S : Finset (V (n+1))) (v : V (n+1)) (hv : v ≠ 0) (i : ZMod 3) :
    (fiber S v i).card ≤ 3^n := by
  obtain ⟨A,ha,-⟩ := flatten S hv i
  exact ha ▸ card_cap A

def push (i : ZMod 3) (x : V n) : V (n+1) := Fin.cons i x

theorem push_inj (i : ZMod 3) : Function.Injective (push (n := n) i) := by
  intro x y h
  funext j
  simpa only [push, Fin.cons_succ] using congrFun h j.succ

theorem tr_push (A B C : Finset (V n)) (i j k : ZMod 3) (h : i + j + k = 0) :
    tr (A.image (push i)) (B.image (push j)) (C.image (push k)) = tr A B C := by
  apply tr_image (push_inj i).injOn (push_inj j).injOn (push_inj k).injOn
  intro x _ y _ z _
  constructor
  · intro he
    funext u
    simpa only [Pi.add_apply, Pi.zero_apply, push, Fin.cons_succ] using congrFun he u.succ
  · intro he
    funext u
    cases u using Fin.cases with
    | zero => simpa only [Pi.add_apply, Pi.zero_apply, push, Fin.cons_zero] using h
    | succ u => simpa only [Pi.add_apply, Pi.zero_apply, push, Fin.cons_succ] using congrFun he u

theorem wt_push (A : Finset (V n)) (i : ZMod 3) : wt (A.image (push i)) = wt A :=
  tr_push A A A i i i (zz3 i)

theorem embed (A : Finset (V n)) (d : ℕ) (h : n ≤ d) :
    ∃ B : Finset (V d), B.card = A.card ∧ wt B = wt A := by
  induction h with
  | refl => exact ⟨A,rfl,rfl⟩
  | step _ ih =>
    obtain ⟨B,hb,hw⟩ := ih
    exact ⟨B.image (push 0), (card_image_of_injective B (push_inj 0)).trans hb,
      (wt_push B 0).trans hw⟩

theorem take_size (n m : ℕ) (hm : m ≤ 3^n) : ∃ A : Finset (V n), A.card = m := by
  obtain ⟨A, -, h⟩ := exists_subset_card_eq (s := (univ : Finset (V n))) (hm.trans_eq (cap n).symm)
  exact ⟨A,h⟩

theorem extend (A : Finset (V n)) (m : ℕ) (ha : A.card ≤ m) (hm : m ≤ 3^n) :
    ∃ B : Finset (V n), A ⊆ B ∧ B.card = m := by
  obtain ⟨B,hs,-,hb⟩ := exists_subsuperset_card_eq (subset_univ A) ha (hm.trans_eq (cap n).symm)
  exact ⟨B,hs,hb⟩

set_option maxHeartbeats 800000 in
theorem outer_bound (P Q m a T : ℕ) (hQ : 0 < Q) (hP : 9 * Q ≤ P)
    (hm : Q ≤ m) (hm' : m ≤ 3*Q) (hl : 2*Q^2 + 3*(m-Q)^2 ≤ 2*T)
    (hmom : 2*P*T + P*m^2 ≤ 3*a*m*(P-m) + 3*m^3) : 2*m ≤ 3*a := by
  let X := m - Q
  have mx : m = Q + X := by omega
  have xq : X ≤ 2*Q := by omega
  change 2*Q^2 + 3*X^2 ≤ 2*T at hl
  have base : m^2 * (9*Q + m) ≤ 9*Q * (2*Q^2 + 3*X^2) := by
    rw [mx]
    zify at hQ xq ⊢
    rcases le_total (X : ℤ) (Q : ℤ) with hx | hx
    · have p := mul_nonneg hQ.le (sq_nonneg (4*(X : ℤ) - 3*(Q : ℤ)))
      have q := mul_nonneg (sq_nonneg (X : ℤ)) (sub_nonneg.mpr hx)
      nlinarith only [p, q, pow_nonneg hQ.le 3]
    · have p := mul_nonneg (sq_nonneg (Q : ℤ)) (sub_nonneg.mpr hx)
      have q := mul_nonneg (sq_nonneg ((X : ℤ) - Q))
        (show (0 : ℤ) ≤ 12*(Q : ℤ) - ((X : ℤ) - Q) by omega)
      nlinarith only [p, q, pow_nonneg hQ.le 3]
  have weighted : m^2 * (P + m) ≤ 2*P*T := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 9*Q by omega)
    nlinarith only [Nat.mul_le_mul_left P base, Nat.mul_le_mul_left (9*Q*P) hl,
      Nat.mul_le_mul_right (m^3) hP]
  have pos : 0 < m * (P-m) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  have split : m^2 * (m + (P-m)) = m^2 * P :=
    congrArg (fun k : ℕ => m^2 * k) (show m + (P-m) = P by omega)
  nlinarith only [hmom, weighted, split]

set_option maxHeartbeats 800000 in
theorem inner_bound (Q y h T U : ℕ) (hq : 0 < Q) (hy : 2*y ≤ Q) (hh : h ≤ Q)
    (hmom : 2*(3*Q)*T + (3*Q)*(Q+y)^2 ≤ 3*h*(Q+y)*(3*Q-(Q+y)) + 3*(Q+y)^3)
    (hu : U + 3*h*(Q-h) ≤ Q^2) (ht : T ≤ U + 2*(Q+y-h)^2) :
    T ≤ Q^2 + 2*y^2 := by
  by_contra! high
  let z := Q - h
  let r := 3*Q - (Q+y)
  have hz : h + z = Q := by omega
  have hr : r + y = 2*Q := by omega
  change U + 3*h*z ≤ Q^2 at hu
  rw [show Q+y-h = y+z by omega] at ht
  change 2*(3*Q)*T + (3*Q)*(Q+y)^2 ≤ 3*h*(Q+y)*r + 3*(Q+y)^3 at hmom
  have cut : z * (Q+y) + y^2 ≤ y * Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*r by omega)
    have low := Nat.mul_le_mul_left (2*(3*Q)) high.le
    zify at low hmom hz hr ⊢
    rw [show (r : ℤ) = 2*(Q : ℤ) - y by omega] at hmom ⊢
    rw [show (h : ℤ) = (Q : ℤ) - z by omega] at hmom
    nlinarith only [hmom, low]
  have bound : 4*y + 5*z ≤ 3*Q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Q+y by omega)
    nlinarith only [cut, Nat.mul_le_mul_left Q hy, Nat.zero_le (y^2)]
  have price : 4*y + 2*z ≤ 3*h := by omega
  nlinarith only [hu, ht, high, Nat.mul_le_mul_left z price]

theorem wt_split {A B : Finset (V n)} (h : Disjoint A B) :
    wt (A ∪ B) = wt A + wt B + 3 * (tr A A B + tr B B A) := by
  unfold wt
  rw [tr_union (A ∪ B) (A ∪ B) h, tr_union_mid A (A ∪ B) h, tr_union_mid B (A ∪ B) h,
    tr_union_right A A h, tr_union_right A B h, tr_union_right B A h, tr_union_right B B h,
    tr_swap A B A, tr_swap B A B, tr_rot B A A, tr_rot A B B]
  omega

theorem wt_compl (A : Finset (V n)) :
    wt A + wt (univ \ A) + 3 * A.card * (3^n - A.card) = (3^n)^2 := by
  let B := univ \ A
  have h : Disjoint A B := Finset.disjoint_sdiff
  have hu : A ∪ B = univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hc : B.card = 3^n - A.card := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), cap]
  have he := tr_union_right A B h
  rw [hu, tr_full, tr_swap A B A, tr_rot B A A, tr_rot A B B] at he
  have hw : wt (univ : Finset (V n)) = (3^n)^2 := by
    unfold wt
    rw [tr_full, cap, pow_two]
  have hs := wt_split h
  rw [hu] at hs
  rw [← hw, hs, ← hc, mul_assoc 3 A.card B.card, he]

theorem wt_insert {A : Finset (V n)} {x : V n} (hx : x ∉ A) :
    wt (insert x A) = wt A + (1 + 3 * tr {x} A A) := by
  have hd : -(x + x) = x := by
    funext i
    exact (show ∀ a : ZMod 3, -(a + a) = a by decide) (x i)
  have hz : tr {x} {x} A = 0 := by
    simp only [tr, Finset.sum_singleton, tr_completion, hd, if_neg hx]
  have ho : wt {x} = 1 := by
    unfold wt tr
    rw [Finset.sum_singleton, Finset.sum_singleton, tr_completion, hd, if_pos
      (Finset.mem_singleton_self x)]
  have he := wt_split (Finset.disjoint_singleton_left.mpr hx)
  rw [Finset.singleton_union, ho, hz, ← tr_rot {x} A A] at he
  omega

theorem wt_cut (A : Finset (V n)) (h : 0 < A.card) :
    ∃ B : Finset (V n), B.card + 1 = A.card ∧ wt A ≤ wt B + 3 * A.card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  have hc := Finset.card_erase_add_one hx
  have hw := wt_insert (Finset.notMem_erase x A)
  rw [Finset.insert_erase hx] at hw
  have hl := tr_le {x} (A.erase x) (A.erase x)
  rw [Finset.card_singleton, one_mul] at hl
  exact ⟨A.erase x, hc, by omega⟩

theorem wt_grow (A : Finset (V n)) (h : A.card < 3^n) :
    ∃ B : Finset (V n), B.card = A.card + 1 ∧
      (3^n - A.card) * (wt B - wt A) ≥ (3^n - A.card) + 3 * (A.card^2 - wt A) := by
  let C := univ \ A
  have hc : C.card = 3^n - A.card := by
    unfold C
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), cap]
  have hu : A ∪ C = univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have he := tr_union_right A A (show Disjoint A C from Finset.disjoint_sdiff)
  rw [hu, tr_full, ← tr_rot C A A] at he
  change A.card * A.card = wt A + tr C A A at he
  have hsum : (∑ x ∈ C, tr {x} A A) = A.card^2 - wt A := by
    have ht : (∑ x ∈ C, tr {x} A A) = tr C A A := by
      simp only [tr, Finset.sum_singleton]
    rw [ht, pow_two, he, Nat.add_sub_cancel_left]
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image C (fun y => tr {y} A A) hne
  have hx' : x ∉ A := (Finset.mem_sdiff.mp hx).2
  have hb : A.card^2 - wt A ≤ (3^n - A.card) * tr {x} A A := by
    rw [← hsum, ← hc]
    calc
      _ ≤ ∑ _y ∈ C, tr {x} A A := Finset.sum_le_sum hm
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨insert x A, Finset.card_insert_of_notMem hx', ?_⟩
  rw [wt_insert hx', Nat.add_sub_cancel_left, mul_add, mul_one,
    mul_left_comm (3^n - A.card) 3]
  omega

theorem wt_three {A B C : Finset (V n)} (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C) (h1 : tr A A B = 0) (h2 : tr A A C = 0) (h3 : tr B B A = 0)
    (h4 : tr B B C = 0) (h5 : tr C C A = 0) (h6 : tr C C B = 0) :
    wt (A ∪ B ∪ C) = wt A + wt B + wt C + 6 * tr A B C := by
  rw [wt_split (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩), wt_split hab,
    tr_union (A ∪ B) C hab, tr_union_mid A C hab, tr_union_mid B C hab,
    tr_union_right C C hab, tr_swap B A C, h1, h2, h3, h4, h5, h6]
  omega

theorem large_fiber (S : Finset (V (n+1))) :
    ∃ (v : V (n+1)) (i : ZMod 3), v ≠ 0 ∧
      2 * 3^(n+1) * wt S + 3^(n+1) * S.card^2 ≤
      3 * (fiber S v i).card * S.card * (3^(n+1) - S.card) + 3*S.card^3 := by
  rw [wt_lines]
  exact f3_hyperplane_moment_bound S

theorem mom_cap_of (S : Finset (V (n+1)))
    (hf : ∀ v : V (n+1), v ≠ 0 → ∀ i, (fiber S v i).card ≤ 3^n) :
    (3^n * 2) * (S.card^2 - wt S) ≥ S.card * (3^(n+1) - S.card) * (S.card - 3^n) := by
  by_cases small : S.card ≤ 3^n
  · simp [Nat.sub_eq_zero_of_le small]
  have low : 3^n ≤ S.card := by omega
  have sz : S.card ≤ 3^(n+1) := (card_le_card (subset_univ S)).trans_eq (cap _)
  obtain ⟨v,i,hv,h⟩ := large_fiber S
  have hb := Nat.mul_le_mul_right (3^(n+1) - S.card)
    (Nat.mul_le_mul_right S.card (Nat.mul_le_mul_left 3 (hf v hv i)))
  have le := h.trans (Nat.add_le_add_right hb _)
  have key : S.card * (3^(n+1) - S.card) * (S.card - 3^n) + 3^n * 2 * wt S ≤
      3^n * 2 * S.card^2 := by
    zify [sz,low] at le ⊢
    simp only [pow_succ] at le ⊢
    linarith only [le]
  simpa only [← Nat.mul_sub] using Nat.le_sub_of_add_le key

theorem moment_cap (S : Finset (V (n+1))) :
    (2 * 3^n) * (S.card^2 - wt S) ≥ S.card * (3^(n+1) - S.card) * (S.card - 3^n) := by
  rw [Nat.mul_comm 2 (3^n)]
  exact mom_cap_of S (fiber_cap S)

set_option maxHeartbeats 600000 in
theorem greedy (A : Finset (V (n+1))) (r : ℕ) (h : A.card + r ≤ 3^(n+1))
    (hr : 3*r ≤ 2*(A.card - 3^n)) :
    ∃ B : Finset (V (n+1)), B.card = A.card + r ∧ wt A + 2*r^2 ≤ wt B := by
  have aux : ∀ k : ℕ, k ≤ r → ∃ B : Finset (V (n+1)),
      B.card = A.card + k ∧ wt A + 2*k*r ≤ wt B := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨A, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, size, gain⟩ := ih (by omega)
      have room : B.card < 3^(n+1) := by omega
      have base : 3^n ≤ B.card := by omega
      have excess : 4*r ≤ 3*(B.card - 3^n) := by omega
      have rate : 2*3^n*(2*r) ≤ 3*B.card*(B.card - 3^n) := by
        calc
          _ = 3^n * (4*r) := by ring
          _ ≤ B.card * (3*(B.card - 3^n)) := Nat.mul_le_mul base excess
          _ = _ := by ring
      have pay : (3^(n+1) - B.card)*(2*r) ≤ 3*(B.card^2 - wt B) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*3^n by positivity)
        calc
          _ = (3^(n+1) - B.card) * (2*3^n*(2*r)) := by ring
          _ ≤ (3^(n+1) - B.card) * (3*B.card*(B.card - 3^n)) :=
            Nat.mul_le_mul_left _ rate
          _ = 3*(B.card * (3^(n+1) - B.card) * (B.card - 3^n)) := by ring
          _ ≤ 3*(2*3^n * (B.card^2 - wt B)) := Nat.mul_le_mul_left 3 (moment_cap B)
          _ = _ := by ring
      obtain ⟨C, step, grow⟩ := wt_grow B room
      have inc : 2*r ≤ wt C - wt B := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt room)
        exact pay.trans ((Nat.le_add_left _ _).trans grow)
      refine ⟨C, by rw [step,size,Nat.add_assoc], ?_⟩
      rw [show 2*(k+1)*r = 2*k*r + 2*r by ring]
      clear grow ih
      omega
  simpa only [pow_two, mul_assoc] using aux r le_rfl

theorem level_disjoint {f : V n → ZMod 3} {A B : Finset (V n)} {i j : ZMod 3}
    (ha : ∀ x ∈ A, f x = i) (hb : ∀ y ∈ B, f y = j) (hne : i ≠ j) : Disjoint A B := by
  exact disjoint_left.mpr fun x hx hy => hne ((ha x hx).symm.trans (hb x hy))

theorem level_zero {f : V n → ZMod 3} (hf : ∀ x y, f (x+y) = f x + f y)
    {A B : Finset (V n)} {i j : ZMod 3}
    (ha : ∀ x ∈ A, f x = i) (hb : ∀ y ∈ B, f y = j) (hne : i ≠ j) : tr A A B = 0 := by
  have h0 : f 0 = 0 := by simpa using (hf 0 0).symm
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  apply sum_eq_zero
  intro z hz
  apply if_neg
  intro he
  have h : i+i+j = 0 := by
    simpa only [hf, ha x hx, ha y hy, hb z hz, h0] using congrArg f he
  exact hne (add_left_cancel ((zz3 i).trans h.symm))

theorem levels {f : V n → ZMod 3} (hf : ∀ x y, f (x+y) = f x + f y)
    {A B C : Finset (V n)} {i j k : ZMod 3}
    (ha : ∀ x ∈ A, f x = i) (hb : ∀ y ∈ B, f y = j) (hc : ∀ z ∈ C, f z = k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card ∧
    wt (A ∪ B ∪ C) = wt A + wt B + wt C + 6 * tr A B C := by
  have ab := level_disjoint ha hb hij
  have ac := level_disjoint ha hc hik
  have bc := level_disjoint hb hc hjk
  refine ⟨?_, wt_three ab ac bc
      (level_zero hf ha hb hij) (level_zero hf ha hc hik) (level_zero hf hb ha hij.symm)
      (level_zero hf hb hc hjk) (level_zero hf hc ha hik.symm) (level_zero hf hc hb hjk.symm)⟩
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]

theorem stack (B C : Finset (V n)) :
    ∃ S : Finset (V (n+1)), S.card = 3^n + B.card + C.card ∧
      wt S = (3^n)^2 + wt B + wt C + 6 * B.card * C.card := by
  have hp (A : Finset (V n)) (i : ZMod 3) : ∀ x ∈ A.image (push i), x 0 = i := by
    intro x hx
    obtain ⟨y,-,rfl⟩ := mem_image.mp hx
    simp [push]
  obtain ⟨hs, hw⟩ := levels (f := fun x : V (n+1) => x 0) (fun _ _ => rfl)
    (hp univ 0) (hp B 1) (hp C 2) (by decide) (by decide) (by decide)
  rw [card_image_of_injective _ (push_inj 0), card_image_of_injective _ (push_inj 1),
    card_image_of_injective _ (push_inj 2), cap] at hs
  rw [wt_push, wt_push, wt_push, tr_push _ _ _ 0 1 2 (by decide), tr_rot univ B C,
    tr_full, show wt (univ : Finset (V n)) = (3^n)^2 by
      unfold wt
      rw [tr_full, cap, sq], ← mul_assoc 6] at hw
  exact ⟨_,hs,hw⟩

theorem split_at (S : Finset (V (n+1))) {v : V (n+1)} (hv : v ≠ 0) (i : ZMod 3) :
    ∃ A B C : Finset (V n), A.card = (fiber S v i).card ∧
      S.card = A.card + B.card + C.card ∧
      wt S ≤ wt A + wt B + wt C + 6 * B.card * C.card := by
  obtain ⟨j,k,hij,hik,hjk,hall⟩ : ∃ j k : ZMod 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ l, l = i ∨ l = j ∨ l = k := by
    have h : ∀ a : ZMod 3, ∃ j k : ZMod 3, a ≠ j ∧ a ≠ k ∧ j ≠ k ∧
      ∀ l, l = a ∨ l = j ∨ l = k := by decide
    exact h i
  have hf (u) : ∀ x ∈ fiber S v u, dot v x = u := fun _ hx => (mem_filter.mp hx).2
  obtain ⟨hs,hw⟩ := levels (dot_add v) (hf i) (hf j) (hf k) hij hik hjk
  have hu : fiber S v i ∪ fiber S v j ∪ fiber S v k = S := by
    ext x
    simp only [fiber,mem_union,mem_filter]
    specialize hall (dot v x)
    tauto
  rw [hu] at hs hw
  obtain ⟨A,ha,wa⟩ := flatten S hv i
  obtain ⟨B,hb,wb⟩ := flatten S hv j
  obtain ⟨C,hc,wc⟩ := flatten S hv k
  refine ⟨A,B,C,ha,by rw [ha,hb,hc,hs], ?_⟩
  rw [wa,wb,wc,hb,hc,hw,tr_rot, mul_assoc 6]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (tr_le _ _ _)) _

theorem wt_sq (A : Finset (V n)) : wt A ≤ A.card^2 := by
  rw [sq]
  exact tr_le A A A

theorem wt_upper (B C : Finset (V n)) :
    wt B + wt C + 6 * B.card * C.card ≤ 2*(B.card + C.card)^2 := by
  nlinarith only [wt_sq B,wt_sq C,two_mul_le_add_sq B.card C.card]

theorem best_split (S : Finset (V (n+1))) :
    ∃ A B C : Finset (V n),
      2*3^(n+1)*wt S + 3^(n+1)*S.card^2 ≤ 3*A.card*S.card*(3^(n+1)-S.card) + 3*S.card^3 ∧
      S.card = A.card + B.card + C.card ∧
      wt S ≤ wt A + wt B + wt C + 6 * B.card * C.card ∧
      wt S ≤ wt A + 2*(S.card-A.card)^2 := by
  obtain ⟨v,i,hv,h⟩ := large_fiber S
  obtain ⟨A,B,C,ha,hs,hw⟩ := split_at S hv i
  rw [← ha] at h
  refine ⟨A,B,C,h,hs,hw,?_⟩
  rw [show S.card - A.card = B.card + C.card by omega]
  linarith only [hw,wt_upper B C]

theorem shrink (B C : Finset (V n)) (z : ℕ) (hz : z ≤ B.card + C.card) :
    ∃ D E : Finset (V n), D.card + E.card + z = B.card + C.card ∧
      wt B + wt C + 6 * B.card * C.card ≤
      wt D + wt E + 6 * D.card * E.card + 5 * (B.card + C.card) * z := by
  induction z generalizing B C with
  | zero => exact ⟨B, C, by simp, by simp⟩
  | succ z ih =>
    have step (X Y : Finset (V n)) (hxy : Y.card ≤ X.card)
        (hsize : z + 1 ≤ X.card + Y.card) :
        ∃ D E : Finset (V n), D.card + E.card + (z + 1) = X.card + Y.card ∧
          wt X + wt Y + 6 * X.card * Y.card ≤
          wt D + wt E + 6 * D.card * E.card + 5 * (X.card + Y.card) * (z + 1) := by
      obtain ⟨A, ha, hcut⟩ := wt_cut X (by omega)
      obtain ⟨D, E, hde, hwt⟩ := ih A Y (by omega)
      refine ⟨D, E, by omega, ?_⟩
      have hcross : 6 * X.card * Y.card = 6 * A.card * Y.card + 6 * Y.card := by
        rw [← ha]
        ring
      have hcost : 5 * (A.card + Y.card) * z ≤ 5 * (X.card + Y.card) * z :=
        Nat.mul_le_mul_right z (by omega)
      have hloss : 3 * X.card + 6 * Y.card ≤ 5 * (X.card + Y.card) := by omega
      rw [hcross, mul_add (5 * (X.card + Y.card)) z 1, mul_one]
      omega
    rcases le_total C.card B.card with h | h
    · exact step B C h hz
    · obtain ⟨D, E, hde, hwt⟩ := step C B h (by omega)
      refine ⟨D, E, by omega, ?_⟩
      rw [add_comm (wt B) (wt C), add_comm B.card C.card,
        show 6 * B.card * C.card = 6 * C.card * B.card by ac_rfl]
      exact hwt

theorem balanced (n m : ℕ) (lo : 3^n ≤ m) (hi : m ≤ 3^(n+1)) :
    ∃ A : Finset (V (n+1)), A.card = m ∧
      2*(3^n)^2 + 3*(m-3^n)^2 ≤ 2*wt A + 1 := by
  rw [pow_succ] at hi
  let b := (m-3^n)/2
  obtain ⟨B,hb⟩ := take_size n b (by omega)
  obtain ⟨C,hc⟩ := take_size n (m-3^n-b) (by omega)
  obtain ⟨A,ha,hw⟩ := stack B C
  refine ⟨A,by omega,?_⟩
  have hB : B.card ≤ wt B := by rw [wt_lines]; omega
  have hC : C.card ≤ wt C := by rw [wt_lines]; omega
  rw [hw]
  rcases show (m-3^n = b+b ∧ C.card = b) ∨ (m-3^n = b+b+1 ∧ C.card = b+1) by
    omega with ⟨e,f⟩ | ⟨e,f⟩
  · rw [e,hb,f]
    rw [hb] at hB
    rw [f] at hC
    nlinarith only [hB,hC,Nat.zero_le b]
  · rw [e,hb,f]
    rw [hb] at hB
    rw [f] at hC
    nlinarith only [hB,hC,Nat.zero_le b]

theorem by_compl (A : Finset (V n)) :
    wt A + 3*A.card*(3^n-A.card) ≤ (3^n)^2 := by
  have := wt_compl A
  omega

theorem dense (A : Finset (V n)) (r : ℕ) (h : A.card+r ≤ 3^n)
    (ha : 3^n ≤ 2*A.card) :
    ∃ B : Finset (V n), B.card = A.card+r ∧ wt A + 2*r^2 ≤ wt B := by
  obtain ⟨B,hs,hb⟩ := extend A (A.card+r) (by omega) h
  refine ⟨B,hb,?_⟩
  have hc : wt (univ \ B) ≤ wt (univ \ A) := by
    apply wt_mono
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hx' => (mem_sdiff.mp hx).2 (hs hx')⟩
  have eq₁ := wt_compl A
  have eq₂ := wt_compl B
  rw [hb] at eq₂
  have p := Nat.mul_le_mul_right r ha
  have ha' : A.card ≤ 3^n := by omega
  zify [ha',h] at eq₁ eq₂ hc p ⊢
  nlinarith only [eq₁,eq₂,hc,p,sq_nonneg (r : ℤ)]

theorem near_plane (A : Finset (V (n+1))) (y : ℕ) (ha : A.card = 3^n+y)
    (hy : 2*y ≤ 3^n) : wt A ≤ (3^n)^2 + 2*y^2 := by
  obtain ⟨H,_,_,hmom,_,_,ht⟩ := best_split A
  rw [pow_succ,mul_comm (3^n) 3,ha] at hmom
  rw [ha] at ht
  exact inner_bound _ _ _ _ _ (by positivity) hy (card_cap H) hmom (by_compl H) ht

theorem enlarge_ordered (B C : Finset (V n)) (y : ℕ)
    (hr : B.card + C.card ≤ 3^n) (hy : 2*y ≤ 3^n)
    (h : 2*y ≤ 3*(B.card+C.card)) (hc : C.card ≤ B.card) :
    ∃ S : Finset (V (n+1)), S.card = 3^n + y + (B.card+C.card) ∧
      (3^n)^2 + 2*y^2 + wt B + wt C + 6*B.card*C.card ≤ wt S := by
  obtain ⟨D,hs,hd⟩ := extend C (C.card+y) (by omega) (by omega)
  obtain ⟨S,he,hw⟩ := stack B D
  refine ⟨S,by omega, ?_⟩
  rw [hw,hd]
  have hh : 2*y ≤ 6*B.card := by omega
  nlinarith only [wt_mono hs, Nat.mul_le_mul_right y hh]

theorem enlarge (B C : Finset (V n)) (y : ℕ)
    (hr : B.card + C.card ≤ 3^n) (hy : 2*y ≤ 3^n)
    (h : 2*y ≤ 3*(B.card+C.card)) :
    ∃ S : Finset (V (n+1)), S.card = 3^n + y + (B.card+C.card) ∧
      (3^n)^2 + 2*y^2 + wt B + wt C + 6*B.card*C.card ≤ wt S := by
  rcases le_total C.card B.card with hle | hle
  · exact enlarge_ordered B C y hr hy h hle
  obtain ⟨S,he,hw⟩ := enlarge_ordered C B y (by omega) hy (by omega) hle
  exact ⟨S,by omega,by nlinarith only [hw]⟩

theorem short_slice (A B C : Finset (V n)) (hr : 2*(B.card+C.card) ≤ A.card)
    (hm : 3^n ≤ A.card + B.card + C.card) :
    ∃ S : Finset (V (n+1)), S.card = A.card + B.card + C.card ∧
      wt A + wt B + wt C + 6*B.card*C.card ≤ wt S := by
  obtain ⟨D,E,he,hd⟩ := shrink B C (3^n-A.card) (by omega)
  obtain ⟨S,hs,hw⟩ := stack D E
  have ha := card_cap A
  refine ⟨S,by omega,?_⟩
  have cost := Nat.mul_le_mul_right (3^n-A.card)
    (show 5*(B.card+C.card) ≤ 3*A.card by omega)
  have := by_compl A
  omega

theorem long_slice (A : Finset (V (n+1))) (B C : Finset (V n))
    (ha : 3^n ≤ A.card) (hr : B.card+C.card ≤ 3^n)
    (hm : A.card + (B.card+C.card) ≤ 3^(n+1)) :
    ∃ S : Finset (V (n+1)), S.card = A.card + B.card + C.card ∧
      wt A + wt B + wt C + 6*B.card*C.card ≤ wt S := by
  let r := B.card+C.card
  let y := A.card-3^n
  have easy (h : ∃ S : Finset (V (n+1)), S.card = A.card + r ∧ wt A + 2*r^2 ≤ wt S) :
      ∃ S : Finset (V (n+1)), S.card = A.card + B.card + C.card ∧
      wt A + wt B + wt C + 6*B.card*C.card ≤ wt S := by
    obtain ⟨S,hs,hw⟩ := h
    refine ⟨S,by omega,?_⟩
    have hb : wt B + wt C + 6*B.card*C.card ≤ 2*r^2 := wt_upper B C
    omega
  by_cases hd : 3^(n+1) ≤ 2*A.card
  · exact easy (dense A r hm hd)
  by_cases hg : 3*r ≤ 2*y
  · exact easy (greedy A r hm hg)
  rw [pow_succ] at hd
  have hy : 2*y ≤ 3^n := by omega
  obtain ⟨S,hs,hw⟩ := enlarge B C y hr hy (by omega)
  have := near_plane A y (by omega) hy
  exact ⟨S,by omega,by omega⟩

def fits (k d : ℕ) : Prop :=
  ∀ S : Finset (V k), S.card ≤ 3^d → ∃ R : Finset (V d), R.card = S.card ∧ wt S ≤ wt R

set_option maxHeartbeats 800000 in
theorem reduce_dim (d : ℕ) (hd : d < n) (ih : ∀ e, fits n e)
    (S : Finset (V (n+1))) (hlo : 3^d ≤ S.card) (hi : S.card ≤ 3^(d+1)) :
    ∃ R : Finset (V (d+1)), R.card = S.card ∧ wt S ≤ wt R := by
  obtain ⟨R,hR,hr⟩ := balanced d S.card hlo hi
  by_cases ok : wt S ≤ wt R
  · exact ⟨R,hR,ok⟩
  have low : 2*(3^d)^2 + 3*(S.card-3^d)^2 ≤ 2*wt S := by omega
  have big : 9*3^d ≤ 3^(n+1) := calc
    _ = 3^(d+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A,B,C,hm,hs,hw,-⟩ := best_split S
  rw [pow_succ,mul_comm (3^d) 3] at hi
  have bound := outer_bound _ _ _ _ _ (by positivity) big hlo hi low hm
  obtain ⟨D,hD,wd⟩ := ih d B (by omega)
  obtain ⟨E,hE,we⟩ := ih d C (by omega)
  have hm' : S.card ≤ 3^(d+1) := by rw [pow_succ]; omega
  have aux : ∃ R : Finset (V (d+1)), R.card = A.card + D.card + E.card ∧
      wt A + wt D + wt E + 6*D.card*E.card ≤ wt R := by
    rcases le_total A.card (3^d) with small | large
    · obtain ⟨F,hF,wf⟩ := ih d A small
      obtain ⟨T,hT,wt'⟩ := short_slice F D E (by omega) (by omega)
      exact ⟨T,by omega,by omega⟩
    obtain ⟨F,hF,wf⟩ := ih (d+1) A (by omega)
    obtain ⟨T,hT,wt'⟩ := long_slice F D E (by omega) (by omega) (by omega)
    exact ⟨T,by omega,by omega⟩
  obtain ⟨T,hT,wt'⟩ := aux
  rw [hD,hE] at wt'
  exact ⟨T,by omega,by omega⟩

theorem all_fit (k : ℕ) : ∀ d, fits k d := by
  induction k with
  | zero =>
    intro d S _
    obtain ⟨T,hT,wt'⟩ := embed S d (Nat.zero_le _)
    exact ⟨T,hT,wt'.symm.le⟩
  | succ n ih =>
    intro d
    induction d with
    | zero =>
      intro S hs
      obtain ⟨T,hT⟩ := take_size 0 S.card hs
      rw [pow_zero] at hs
      have hsmall : S.card^2 ≤ S.card := by
        rcases show S.card = 0 ∨ S.card = 1 by omega with h | h <;> simp [h]
      refine ⟨T,hT,?_⟩
      exact (wt_sq S).trans (hsmall.trans (by rw [wt_lines,hT]; omega))
    | succ d ih' =>
      intro S hs
      by_cases hd : n ≤ d
      · obtain ⟨T,hT,wt'⟩ := embed S (d+1) (by omega)
        exact ⟨T,hT,wt'.symm.le⟩
      by_cases hlo : 3^d ≤ S.card
      · exact reduce_dim d (by omega) ih S hlo hs
      obtain ⟨T,hT,wt'⟩ := ih' S (by omega)
      obtain ⟨U,hU,wu⟩ := embed T (d+1) (by omega)
      exact ⟨U,hU.trans hT,wt'.trans_eq wu.symm⟩

end TriF

theorem f3_line_count_compress {n : ℕ} (d : ℕ) (S : Finset (Fin n → ZMod 3))
    (h : S.card ≤ 3^d) :
    ∃ R : Finset (Fin d → ZMod 3), R.card = S.card ∧ f3_line_count S ≤ f3_line_count R := by
  obtain ⟨R,hr,hw⟩ := TriF.all_fit n d S h
  rw [TriF.wt_lines,TriF.wt_lines,hr] at hw
  exact ⟨R,hr,by omega⟩
