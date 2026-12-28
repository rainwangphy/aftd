import AFTD.Prelude

/-!
# ejr_unmarked_rate_gap

Topic: social_choice   Node: b38d1d3a463d

Provenance: original. Related work: OP-22, IN-3090. Refutation of the proposed local charge in the unmarked groups of ejr_mixed_high_bases. Generalizes the 2 by 3 product in experiment 84675. See also ejr_local_credit_criterion, ejr_no_uniform_zero_reserve and arXiv:2302.01989 Proposition 7. The rows have zero initial hits and the columns have one. The credit divided by s−1 reaches one despite the expenditure obstruction.

For every natural s and rational t with 1<t<s<2t there are positive rational x,y with t(x+y)=s and x+y/2<1 such that x(t−1)+y(t−1/2)>s−1 and the following holds. Let W be a set of triples with coordinates in Fin(s−1), Fin s, Fin s. Suppose that for every row i and column j either W contains at least s triples in row i or it contains at least s−1 triples in column j. Then |W|>(s−1)x(t−1)+s y(t−1/2).
-/

open Finset

theorem ejr_unmarked_rate_gap (s : ℕ) (t : ℚ) (ht : 1 < t)
    (hl : t < s) (hu : (s : ℚ) < 2*t) :
    ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ t*(x+y) = s ∧ x+y/2 < 1 ∧
      (s : ℚ) - 1 < x*(t-1) + y*(t-1/2) ∧
      ∀ W : Finset (Fin (s-1) × Fin s × Fin s),
        (∀ i j, s ≤ (W.filter fun c => c.1 = i).card ∨
          s ≤ 1 + (W.filter fun c => c.2.1 = j).card) →
        ((s : ℚ) - 1)*x*(t-1) + s*y*(t-1/2) < W.card := by
  have hs : (1:ℚ) < s := ht.trans hl
  have hn : 1 < s := by exact_mod_cast hs
  have tp : 0 < t := by linarith
  have sp : (0:ℚ) < s := by linarith
  have dp : 0 < (s : ℚ) + t - 1 := by linarith
  let x := (2*t-s)*s / (t*(s+t-1))
  let y := (s : ℚ)/t-x
  have xp : 0 < x := div_pos (mul_pos (by linarith) sp) (mul_pos tp dp)
  have yp : 0 < y := by
    have z : 0 < 2*(s : ℚ)-t-1 := by linarith
    have e : y = (2*s-t-1)*s/(t*(s+t-1)) := by
      unfold y x
      field_simp
      ring
    rw [e]
    exact div_pos (mul_pos z sp) (mul_pos tp dp)
  have sum : t*(x+y) = s := by
    unfold y
    rw [add_sub_cancel, mul_div_cancel₀ _ tp.ne']
  have g : 0 < x*(t-1) := mul_pos xp (by linarith)
  have gap : (2-2*x-y)*s = x*(t-1) := by
    unfold y x
    field_simp
    ring
  have h : x+y/2 < 1 := by
    have pos := pos_of_mul_pos_left (gap.trans_gt g) sp.le
    linarith
  have rhs : x*(t-1) + y*(t-1/2) = (s : ℚ)-1+(2-2*x-y)/2 := by
    linarith only [sum]
  refine ⟨x,y,xp,yp,sum,h,by linarith only [h,rhs],?_⟩
  intro W cover
  have count : (s-1)*s ≤ W.card := by
    by_cases all : ∀ i, s ≤ (W.filter fun c => c.1 = i).card
    · calc
        _ = ∑ _ : Fin (s-1), s := by simp
        _ ≤ ∑ i : Fin (s-1), (W.filter fun c => c.1 = i).card := sum_le_sum fun i _ => all i
        _ = W.card := (card_eq_sum_card_fiberwise (f := fun c => c.1) (s := W)
          (t := univ) (fun _ _ => mem_univ _)).symm
    push Not at all
    obtain ⟨i,bad⟩ := all
    have high (j : Fin s) : s-1 ≤ (W.filter fun c => c.2.1 = j).card := by
      have := (cover i j).resolve_left bad.not_ge
      omega
    calc
      _ = ∑ _ : Fin s, (s-1) := by simp [mul_comm]
      _ ≤ ∑ j : Fin s, (W.filter fun c => c.2.1 = j).card := sum_le_sum fun j _ => high j
      _ = W.card := (card_eq_sum_card_fiberwise (f := fun c => c.2.1) (s := W)
        (t := univ) (fun _ _ => mem_univ _)).symm
  have wc : ((s : ℚ)-1)*s ≤ W.card := by
    have hq : (((s-1)*s : ℕ) : ℚ) ≤ W.card := by exact_mod_cast count
    simpa [Nat.cast_sub hn.le] using hq
  have v := congrArg (fun u : ℚ => u*s) rhs
  linarith only [v,gap,g,wc]
