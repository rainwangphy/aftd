import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs

/-!
# cv_sp_rational_branch_of_polynomial_germ

Topic: quantum_mechanics   Node: 45ce1574cc38

Provenance: helper lemma. Inductive branch reduction for OP-3076

At any interior input r, if a filter lies below the neighborhood filter at r, contains the point r in its support, and every real polynomial has an eventual weak sign on that filter, then the evaluation of any binary series-parallel CV tree agrees eventually with a rational function whose denominator is positive at r.
-/

open Filter Polynomial SeriesParallelTree cv_negativity_hierarchical_unique_transition_sp_motifs in
theorem cv_sp_rational_branch_of_polynomial_germ (H : SeriesParallelTree) (r : ℝ) (hr : r ∈ Set.Ioo 0 1)
    (l : Filter ℝ) (hl : l ≤ nhds r) (here : pure r ≤ l)
    (hsign : ∀ p : Polynomial ℝ,
      (∀ᶠ x in l, 0 ≤ p.eval x) ∨ (∀ᶠ x in l, p.eval x ≤ 0)) :
    ∃ p q : Polynomial ℝ, 0 < q.eval r ∧
      ∀ᶠ x in l, cv_eval H x = p.eval x / q.eval x := by
  induction H with
  | leaf =>
    refine ⟨Polynomial.X, 1, by simp, ?_⟩
    filter_upwards with x
    simp [cv_eval]
  | series H J ihH ihJ =>
    obtain ⟨p,q,hq,heq⟩ := ihH
    obtain ⟨s,u,hu,heq'⟩ := ihJ
    refine ⟨p*s,q*u,by simpa using mul_pos hq hu,?_⟩
    filter_upwards [heq,heq'] with x hx hy
    simp only [cv_eval, eval_mul, hx, hy]
    ring
  | parallel H J ihH ihJ =>
    obtain ⟨p,q,hq,heq⟩ := ihH
    obtain ⟨s,u,hu,heq'⟩ := ihJ
    have hp_at : cv_eval H r = p.eval r / q.eval r := by
      have h := here heq
      exact h
    have hs_at : cv_eval J r = s.eval r / u.eval r := by
      have h := here heq'
      exact h
    have a0 := (pos_lt_one H r hr.1 hr.2).1
    have a1 := (pos_lt_one H r hr.1 hr.2).2
    have b0 := (pos_lt_one J r hr.1 hr.2).1
    have b1 := (pos_lt_one J r hr.1 hr.2).2
    rw [hp_at] at a0 a1
    rw [hs_at] at b0 b1
    have ppos : 0 < p.eval r := (div_pos_iff_of_pos_right hq).mp a0
    have spos : 0 < s.eval r := (div_pos_iff_of_pos_right hu).mp b0
    have psmall : p.eval r < q.eval r := (div_lt_one hq).mp a1
    have ssmall : s.eval r < u.eval r := (div_lt_one hu).mp b1
    have hqev : ∀ᶠ x in l, 0 < q.eval x := hl (q.continuousAt.eventually (lt_mem_nhds hq))
    have huev : ∀ᶠ x in l, 0 < u.eval x := hl (u.continuousAt.eventually (lt_mem_nhds hu))
    have interior : ∀ᶠ x in l, x ∈ Set.Ioo (0:ℝ) 1 := hl (IsOpen.mem_nhds isOpen_Ioo hr)
    rcases hsign (p*u-s*q) with hl' | hr'
    · let den := p*u+(q-p)*(u-s)
      have denpos : 0 < den.eval r := by
        dsimp [den]
        simp only [eval_add,eval_mul,eval_sub]
        exact add_pos (mul_pos ppos hu) (mul_pos (sub_pos.mpr psmall) (sub_pos.mpr ssmall))
      refine ⟨p*u,den,denpos,?_⟩
      filter_upwards [heq,heq',hqev,huev,interior,hl'] with x hx hy hqx hux hx01 hcmp
      have aval := pos_lt_one H x hx01.1 hx01.2
      have bval := pos_lt_one J x hx01.1 hx01.2
      rw [hx] at aval
      rw [hy] at bval
      simp only [eval_sub,eval_mul] at hcmp
      have cmp : s.eval x / u.eval x ≤ p.eval x / q.eval x := by
        rw [div_le_div_iff₀ hux hqx]
        nlinarith
      have dpos : 0 < (den.eval x) := by
        dsimp [den]
        simp only [eval_add,eval_mul,eval_sub]
        have ap : 0 < p.eval x := (div_pos_iff_of_pos_right hqx).mp aval.1
        have aq : p.eval x < q.eval x := (div_lt_one hqx).mp aval.2
        have bs : s.eval x < u.eval x := (div_lt_one hux).mp bval.2
        exact add_pos (mul_pos ap hux) (mul_pos (sub_pos.mpr aq) (sub_pos.mpr bs))
      simp only [cv_eval,cv_parallel,hx,hy,max_eq_left cmp,eval_mul]
      dsimp [den] at dpos ⊢
      simp only [eval_add,eval_mul,eval_sub] at dpos ⊢
      field_simp
      <;> ring
    · let den := s*q+(q-p)*(u-s)
      have denpos : 0 < den.eval r := by
        dsimp [den]
        simp only [eval_add,eval_mul,eval_sub]
        exact add_pos (mul_pos spos hq) (mul_pos (sub_pos.mpr psmall) (sub_pos.mpr ssmall))
      refine ⟨s*q,den,denpos,?_⟩
      filter_upwards [heq,heq',hqev,huev,interior,hr'] with x hx hy hqx hux hx01 hcmp
      have aval := pos_lt_one H x hx01.1 hx01.2
      have bval := pos_lt_one J x hx01.1 hx01.2
      rw [hx] at aval
      rw [hy] at bval
      simp only [eval_sub,eval_mul] at hcmp
      have cmp : p.eval x / q.eval x ≤ s.eval x / u.eval x := by
        rw [div_le_div_iff₀ hqx hux]
        nlinarith
      have dpos : 0 < (den.eval x) := by
        dsimp [den]
        simp only [eval_add,eval_mul,eval_sub]
        have bp : 0 < s.eval x := (div_pos_iff_of_pos_right hux).mp bval.1
        have aq : p.eval x < q.eval x := (div_lt_one hqx).mp aval.2
        have bs : s.eval x < u.eval x := (div_lt_one hux).mp bval.2
        exact add_pos (mul_pos bp hqx) (mul_pos (sub_pos.mpr aq) (sub_pos.mpr bs))
      simp only [cv_eval,cv_parallel,hx,hy,max_eq_right cmp,eval_mul]
      dsimp [den] at dpos ⊢
      simp only [eval_add,eval_mul,eval_sub] at dpos ⊢
      field_simp
      <;> ring
