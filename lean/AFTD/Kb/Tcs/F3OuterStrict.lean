import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3HyperplaneMomentBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_outer_strict

Topic: combinatorics   Node: ed02e034945c

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

Suppose d<n, Q=3^d and 2y≤Q. A set of Q+y points in ternary dimension n+1 matching or exceeding every weight in dimension d+1 either lies on a single level of a nonzero form or has such a level with Q points and weight Q².
-/

set_option maxHeartbeats 1200000
open TriF Finset
namespace TriO
variable {n : ℕ}

-- The half-density restriction absorbs the rounding loss in the competitor.
set_option maxHeartbeats 600000 in
lemma rounded (P Q m a T : ℕ) (hQ : Q = 1 ∨ 3 ≤ Q) (hP : 9 * Q ≤ P)
    (hm : Q ≤ m) (hm' : 2*m ≤ 3*Q) (hl : 2*Q^2 + 3*(m-Q)^2 ≤ 2*T+1)
    (hmom : 2*P*T + P*m^2 ≤ 3*a*m*(P-m) + 3*m^3) : 2*m ≤ 3*a := by
  have base : m^2 * (9*Q + m) ≤ 9*Q * (2*T) := by
    rcases hQ with hQ | hQ
    · subst Q
      have hm1 : m = 1 := by omega
      subst m
      norm_num at hl ⊢
      omega
    let x := m-Q
    have mx : m = Q+x := by omega
    have xq : 2*x ≤ Q := by omega
    change 2*Q^2 + 3*x^2 ≤ 2*T+1 at hl
    rw [mx]
    zify at hQ xq hl ⊢
    have hq : (8:ℤ) ≤ (Q:ℤ)^2 := by nlinarith only [hQ]
    have l : 0 ≤ 55*(Q:ℤ)^2 - 58*Q*x + 4*x^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left xq (show (0:ℤ) ≤ Q by omega),
        sq_nonneg (Q:ℤ), sq_nonneg (x:ℤ)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr xq) l,
      mul_le_mul_of_nonneg_left hq (show (0:ℤ) ≤ Q by omega),
      mul_le_mul_of_nonneg_left hl (show (0:ℤ) ≤ Q by omega)]
  have weighted : m^2 * (P + m) ≤ 2*P*T := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 9*Q by omega)
    nlinarith only [Nat.mul_le_mul_left P base, Nat.mul_le_mul_right (m^3) hP]
  have pos : 0 < m * (P-m) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  have split : m^2 * (m + (P-m)) = m^2 * P :=
    congrArg (fun k : ℕ => m^2 * k) (show m + (P-m) = P by omega)
  nlinarith only [hmom, weighted, split]

-- Keep the actual level sets for the equality case.
lemma keep (S : Finset (V n)) (v : V n) (i : ZMod 3) :
    ∃ B C : Finset (V n),
      S.card = (fiber S v i).card + B.card + C.card ∧
      wt S ≤ wt (fiber S v i) + wt B + wt C + 6 * B.card * C.card := by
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
  refine ⟨_,_,hs,?_⟩
  rw [hw,tr_rot, mul_assoc 6]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (tr_le _ _ _)) _

-- Retaining the one new diagonal triple gives a strict comparison.
set_option maxHeartbeats 600000 in
lemma grow_strict (A : Finset (V (n+1))) (r : ℕ) (h : A.card + r ≤ 3^(n+1))
    (hr : 3*r ≤ 2*(A.card - 3^n)) (hr' : 0 < r) :
    ∃ B : Finset (V (n+1)), B.card = A.card + r ∧ wt A + 2*r^2 < wt B := by
  have aux : ∀ k : ℕ, k ≤ r → ∃ B : Finset (V (n+1)),
      B.card = A.card + k ∧ wt A + 2*k*r + k ≤ wt B := by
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
      have inc : 2*r + 1 ≤ wt C - wt B := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt room)
        rw [mul_add, mul_one, add_comm]
        exact (Nat.add_le_add_left pay _).trans grow
      refine ⟨C, by rw [step,size,Nat.add_assoc], ?_⟩
      rw [show 2*(k+1)*r = 2*k*r + 2*r by ring]
      clear grow ih
      omega
  obtain ⟨B,hB,g⟩ := aux r le_rfl
  refine ⟨B,hB,?_⟩
  rw [pow_two, ← mul_assoc]
  omega

lemma bigger_ordered (B C : Finset (V n)) (z : ℕ)
    (hr : B.card + C.card + z ≤ 3^n) (hz : 0 < z)
    (h : 2*z < 3*(B.card+C.card)) (hc : C.card ≤ B.card) :
    ∃ S : Finset (V (n+1)), S.card = 3^n + z + (B.card+C.card) ∧
      (3^n)^2 + 2*z^2 + wt B + wt C + 6*B.card*C.card < wt S := by
  obtain ⟨D,hs,hd⟩ := extend C (C.card+z) (by omega) (by omega)
  obtain ⟨S,he,hw⟩ := stack B D
  refine ⟨S,by omega, ?_⟩
  rw [hw,hd]
  have hh : 2*z < 6*B.card := by omega
  nlinarith only [wt_mono hs, Nat.mul_lt_mul_of_pos_right hh hz]

lemma bigger (B C : Finset (V n)) (z : ℕ)
    (hr : B.card + C.card + z ≤ 3^n) (hz : 0 < z) (h : 2*z < 3*(B.card+C.card)) :
    ∃ S : Finset (V (n+1)), S.card = 3^n + z + (B.card+C.card) ∧
      (3^n)^2 + 2*z^2 + wt B + wt C + 6*B.card*C.card < wt S := by
  rcases le_total C.card B.card with hle | hle
  · exact bigger_ordered B C z hr hz h hle
  obtain ⟨S,he,hw⟩ := bigger_ordered C B z (by omega) hz (by omega) hle
  exact ⟨S,by omega,by nlinarith only [hw]⟩

lemma smaller (A B C : Finset (V n)) (hr : 2*(B.card+C.card) ≤ A.card)
    (ha : A.card < 3^n) (hm : 3^n ≤ A.card + B.card + C.card) :
    ∃ S : Finset (V (n+1)), S.card = A.card + B.card + C.card ∧
      wt A + wt B + wt C + 6*B.card*C.card < wt S := by
  obtain ⟨D,E,he,hd⟩ := shrink B C (3^n-A.card) (by omega)
  obtain ⟨S,hs,hw⟩ := stack D E
  refine ⟨S,by omega,?_⟩
  have cost := Nat.mul_lt_mul_of_pos_right
    (show 5*(B.card+C.card) < 3*A.card by omega) (Nat.sub_pos_of_lt ha)
  have := by_compl A
  omega

set_option maxHeartbeats 800000 in
lemma equality {d m w : ℕ} (A B C : Finset (V n))
    (hlo : 3^d ≤ m) (hhi : 2*m ≤ 3*3^d) (hbig : 2*m ≤ 3*A.card)
    (hs : m = A.card + B.card + C.card)
    (hw : w ≤ wt A + wt B + wt C + 6*B.card*C.card)
    (hopt : ∀ R : Finset (V (d+1)), R.card = m → wt R ≤ w) :
    A.card = m ∨ (A.card = 3^d ∧ wt A = (3^d)^2) := by
  by_cases full : A.card = m
  · exact .inl full
  right
  obtain ⟨D,hD,wD⟩ := all_fit n d B (by omega)
  obtain ⟨E,hE,wE⟩ := all_fit n d C (by omega)
  rw [← hD, ← hE] at hs hw
  rcases lt_trichotomy A.card (3^d) with small | same | large
  · obtain ⟨F,hF,wF⟩ := all_fit n d A small.le
    obtain ⟨T,hT,t⟩ := smaller F D E (by omega) (by omega) (by omega)
    have := hopt T (by omega)
    omega
  · obtain ⟨T,hT,t⟩ := stack D E
    have top := hopt T (by omega)
    have capA := wt_sq A
    rw [same] at capA
    exact ⟨same,by omega⟩
  have size : m ≤ 3^(d+1) := by rw [pow_succ]; omega
  obtain ⟨F,hF,wF⟩ := all_fit n (d+1) A (by omega)
  let z := A.card - 3^d
  by_cases hg : 3*(D.card+E.card) ≤ 2*z
  · obtain ⟨T,hT,t⟩ := grow_strict F (D.card+E.card) (by omega) (by omega) (by omega)
    have top := hopt T (by omega)
    have := wt_upper D E
    omega
  obtain ⟨T,hT,t⟩ := bigger D E z (by omega) (by omega) (by omega)
  have top := hopt T (by omega)
  have := near_plane F z (by omega) (by omega)
  omega

end TriO

open TriO

theorem f3_outer_strict {d n y : ℕ} (hd : d < n) (hy : 2*y ≤ 3^d)
    (S : Finset (V (n+1))) (hs : S.card = 3^d+y)
    (hopt : ∀ R : Finset (V (d+1)), R.card = S.card → wt R ≤ wt S) :
    ∃ (v : V (n+1)) (i : ZMod 3), v ≠ 0 ∧
      ((fiber S v i).card = S.card ∨ ((fiber S v i).card = 3^d ∧ wt (fiber S v i) = (3^d)^2)) := by
  have big : 9*3^d ≤ 3^(n+1) := calc
    _ = 3^(d+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have q : 3^d = 1 ∨ 3 ≤ 3^d := by
    cases d with
    | zero => exact Or.inl (by simp)
    | succ k =>
      right
      rw [pow_succ]
      have : 0 < 3^k := by positivity
      omega
  obtain ⟨R,hR,hr⟩ := balanced d S.card (by omega) (by rw [pow_succ]; omega)
  have top := hopt R hR
  obtain ⟨v,i,hv,mom⟩ := large_fiber S
  obtain ⟨B,C,size,weight⟩ := keep S v i
  have bound := rounded _ _ _ _ _ q big (by omega) (by omega) (by omega) mom
  exact ⟨v,i,hv,equality _ _ _ (by omega) (by omega) bound size weight hopt⟩
