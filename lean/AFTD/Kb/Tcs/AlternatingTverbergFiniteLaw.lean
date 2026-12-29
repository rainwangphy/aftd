import AFTD.Prelude

/-!
# alternating_tverberg_finite_law

Topic: combinatorics   Node: e9dc1086798c

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1 and Question 3. Finite averaging variant of https://itsdavis.com/solved-conjectures/results/interleaving-convex-curves/proof/ Corollary 5. The online argument gives the stronger constant 13.

Given finitely many magnitudes a between zero and one, a single finite symmetric probability law has probability between a/64 and a/16 of reaching magnitude 32 after scaling by a. The truncated scaled variables have zero mean and second moment at most 128a.
-/

set_option maxHeartbeats 3000000

private theorem alternating_tverberg_finite_law_aux (T : Finset ℝ)
    (hT : ∀ a ∈ T, 0 < a) :
    ∃ (y : ℝ) (n : ℕ) (w c : Fin n → ℝ),
      0 ≤ y ∧ (y = 0 ∨ y ∈ T) ∧ (∀ a ∈ T, a ≤ y) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = y / 32 ∧
      (∀ j, 32 ≤ |y * c j|) ∧
      (∀ a ∈ T,
        (∑ j, if 32 ≤ |a * c j| then w j else 0) = a / 32 ∧
        y * (∑ j, if 32 ≤ |a * c j| then 0 else w j * (a * c j)^2) ≤
          32*a*(y-a) ∧
        (∑ j, if 32 ≤ |a * c j| then 0 else w j * (a * c j)) = 0) ∧
      ∀ g : ℝ → ℝ, (∑ j, w j * g (c j)) = ∑ j, w j * g (-c j) := by
  classical
  revert hT
  refine Finset.induction_on_max T ?_ ?_
  · intro _
    refine ⟨0, 0, (fun _ => 0), (fun _ => 0), le_rfl, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · exact fun j => Fin.elim0 j
    · simp
    · exact fun j => Fin.elim0 j
    · simp
    · simp
  intro x U hlt ih hpos
  have hx := hpos x (Finset.mem_insert_self x U)
  have hU : ∀ a ∈ U, 0 < a := fun a ha => hpos a (Finset.mem_insert_of_mem ha)
  obtain ⟨y,n,w,c,hy,hyU,hmax,hw,hsum,hsup,hspec,hsym⟩ := ih hU
  have hyx : y < x := by
    rcases hyU with e | h
    · rw [e]
      exact hx
    · exact hlt y h
  let b : ℝ := (x-y)/64
  let q : ℝ := 32/x
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hyx.le) (by norm_num)
  have hxq : x*q = 32 := mul_div_cancel₀ 32 hx.ne'
  let W : Fin ((n+1)+1) → ℝ :=
    Fin.cons (α := fun _ => ℝ) b (Fin.cons (α := fun _ => ℝ) b w)
  let C : Fin ((n+1)+1) → ℝ :=
    Fin.cons (α := fun _ => ℝ) q (Fin.cons (α := fun _ => ℝ) (-q) c)
  have hW : ∀ j, 0 ≤ W j := by
    intro j
    cases j using Fin.cases with
    | zero => simpa only [W, Fin.cons_zero] using hb
    | succ j =>
      cases j using Fin.cases with
      | zero => simpa only [W, Fin.cons_succ, Fin.cons_zero] using hb
      | succ k => simpa only [W, Fin.cons_succ] using hw k
  have total : (∑ j, W j) = x / 32 := by
    simp only [W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]
    dsimp [b]
    ring
  have full : ∀ j, 32 ≤ |x * C j| := by
    intro j
    cases j using Fin.cases with
    | zero => norm_num [C, hxq]
    | succ j =>
      cases j using Fin.cases with
      | zero => norm_num [C, mul_neg, hxq]
      | succ k =>
        simp only [C, Fin.cons_succ]
        have h := hsup k
        rw [abs_mul, abs_of_nonneg hy] at h
        rw [abs_mul, abs_of_pos hx]
        exact h.trans (mul_le_mul_of_nonneg_right hyx.le (abs_nonneg _))
  refine ⟨x, (n+1)+1, W, C, hx.le, Or.inr (Finset.mem_insert_self _ _), ?_, hW,
    total, full, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hu
    · exact le_rfl
    · exact (hlt a hu).le
  · intro a ha
    rcases Finset.mem_insert.mp ha with e | hu
    · subst a
      simp only [full, if_true]
      exact ⟨total, by simp, by simp⟩
    have ha0 := hU a hu
    have hay := hmax a hu
    have hyp : 0 < y := ha0.trans_le hay
    have hax := hlt a hu
    have small : ¬ 32 ≤ |a*q| := by
      dsimp [q]
      rw [abs_of_nonneg (by positivity), ← mul_div_assoc]
      exact not_le_of_gt ((div_lt_iff₀ hx).mpr (by linarith))
    have small' : ¬ 32 ≤ |a*(-q)| := by simpa only [mul_neg, abs_neg] using small
    obtain ⟨htail,hmoment,hmean⟩ := hspec a hu
    refine ⟨?_, ?_, ?_⟩
    · simpa only [W, C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        if_neg small, if_neg small', zero_add] using htail
    · simp only [W, C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        if_neg small, if_neg small']
      simp only [mul_neg, neg_sq]
      have scale : x * (x * (2*b*(a*q)^2)) = 32*a^2*(x-y) := by
        dsimp [b, q]
        field_simp
        <;> ring
      have step := mul_le_mul_of_nonneg_right hyx.le
        (show 0 ≤ x * (2*b*(a*q)^2) by positivity)
      have old := mul_le_mul_of_nonneg_left hmoment hx.le
      apply le_of_mul_le_mul_left _ hyp
      linarith only [scale, step, old]
    · simp only [W, C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        if_neg small, if_neg small', hmean]
      ring
  · intro g
    simp only [W, C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_neg]
    rw [hsym g]
    ring

/-- Given finitely many magnitudes a between zero and one, a single finite symmetric probability law has probability between a/64 and a/16 of reaching magnitude 32 after scaling by a. The truncated scaled variables have zero mean and second moment at most 128a. -/
theorem alternating_tverberg_finite_law (S : Finset ℝ)
    (hS : ∀ a ∈ S, 0 ≤ a ∧ a ≤ 1) :
    ∃ (n : ℕ) (w c : Fin n → ℝ), (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∀ a ∈ S,
        a / 64 ≤ (∑ j, if 32 ≤ |a * c j| then w j else 0) ∧
        (∑ j, if 32 ≤ |a * c j| then w j else 0) ≤ a / 16 ∧
        (∑ j, if 32 ≤ |a * c j| then 0 else w j * (a * c j)^2) ≤ 128*a ∧
        (∑ j, if 32 ≤ |a * c j| then 0 else w j * (a * c j)) = 0) ∧
      ∀ g : ℝ → ℝ, (∑ j, w j * g (c j)) = ∑ j, w j * g (-c j) := by
  classical
  let T := insert (32 : ℝ) (S.filter (fun a => 0 < a))
  have bounds : ∀ a ∈ T, 0 < a ∧ a ≤ 32 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with e | h
    · subst a
      norm_num
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp h
    exact ⟨hp, (hS a hs).2.trans (by norm_num)⟩
  obtain ⟨y,n,w,c,_,hy,hmax,hw,total,_,spec,sym⟩ :=
    alternating_tverberg_finite_law_aux T (fun a ha => (bounds a ha).1)
  have eq : y = 32 := by
    refine le_antisymm ?_ (hmax 32 (Finset.mem_insert_self _ _))
    rcases hy with e | h
    · rw [e]
      norm_num
    · exact (bounds y h).2
  subst y
  refine ⟨n,w,c,hw,by norm_num at total; exact total,?_,sym⟩
  intro a ha
  rcases (hS a ha).1.eq_or_lt with e | hp
  · subst a
    norm_num
  obtain ⟨ht,hm,hz⟩ := spec a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,hp⟩))
  refine ⟨?_, ?_, ?_, hz⟩
  · linarith only [ht, hp]
  · linarith only [ht, hp]
  · linarith only [hm, sq_nonneg a, hp]
