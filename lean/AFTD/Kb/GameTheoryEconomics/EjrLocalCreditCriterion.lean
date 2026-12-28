import AFTD.Prelude

/-!
# ejr_local_credit_criterion

Topic: social_choice   Node: af3ecd9e83d7

Provenance: original. Related work: OP-22, IN-3090. Compare single-size prices in arXiv:2302.01989 Proposition 7, the adjacent result in Proposition 8, ejr_completion_from_pooled_reserve and ejr_ranking_of_staged_credits. The two-by-three grid of experiment 84675 shows why a voter at deficit s cannot always be charged over s−1 hits. This characterizes uniform validity of a local rule over all populations, with no fixed electorate.

Fix k voter types. Each type i has an initial natural approval count u_i and a nonnegative rational credit p_i. Let D be a finite set of pairs (r,F) of a natural level and a set of types, with u_i<r for each i in F. The following are equivalent. First, for each pair in D, the sum over F of p_i divided by r−u_i is at least one. Second, for every finite voter type I and finite candidate type C with decidable candidate equality, every assignment of voters to the k types and every approval profile, some candidate set W of size at most the sum of voter credits satisfies all the following demands. For every level r and voter subset G, require the pair consisting of r and the set of types in G to belong to D, the voter-to-type assignment on G to be injective, and the existence of a candidate set T contained in every member’s ballot with u_i+|T| at least r for every member of type i. Whenever those conditions hold, some member of G has initial count plus approvals in W at least r. Voter types may have zero or multiple copies in the electorate.
-/

open Finset
namespace EJRLocal
variable {k : ℕ}

set_option maxHeartbeats 1200000 in
private lemma suffice (u : Fin k → ℕ) (p : Fin k → ℚ) (pos : ∀ i, 0 ≤ p i)
    (D : Finset (ℕ × Finset (Fin k)))
    (pay : ∀ e ∈ D, 1 ≤ ∑ i ∈ e.2, p i / ((e.1-u i : ℕ) : ℚ))
    (I C : Type) [Fintype I] [Fintype C] [DecidableEq C]
    (t : I → Fin k) (A : I → Finset C) :
    ∃ W : Finset C, (W.card : ℚ) ≤ ∑ j, p (t j) ∧
      ∀ (r : ℕ) (G : Finset I), (r, G.image t) ∈ D → Set.InjOn t (G : Set I) →
        (∃ T : Finset C, ∀ j ∈ G, T ⊆ A j ∧ r ≤ u (t j) + T.card) →
        ∃ j ∈ G, r ≤ u (t j) + (A j ∩ W).card := by
  classical
  let rate (r : ℕ) (j : I) := p (t j) / ((r-u (t j) : ℕ) : ℚ)
  let bad (W : Finset C) (r : ℕ) (G : Finset I) :=
    (r,G.image t) ∈ D ∧ Set.InjOn t (G : Set I) ∧
    (∃ T : Finset C, ∀ j ∈ G, T ⊆ A j ∧ r ≤ u (t j) + T.card) ∧
    ∀ j ∈ G, u (t j) + (A j ∩ W).card < r
  have aux (b : ℕ) (W : Finset C) (q : I → ℚ) (space : Fintype.card C ≤ W.card + b)
      (nn : ∀ j, 0 ≤ q j)
      (fund : ∀ r G, bad W r G → ∀ j ∈ G,
        ((r : ℚ) - u (t j) - (A j ∩ W).card) * rate r j ≤ q j) :
      ∃ V : Finset C, (V.card : ℚ) ≤ W.card + ∑ j, q j ∧ ∀ r G, ¬bad V r G := by
    induction b using Nat.strong_induction_on generalizing W q with
    | h b ih =>
      let R := D.filter fun e => ∃ G, bad W e.1 G
      by_cases ex : R.Nonempty
      case neg =>
        refine ⟨W,le_add_of_nonneg_right (sum_nonneg fun j _ => nn j),?_⟩
        exact fun r G h => ex ⟨_,mem_filter.mpr ⟨h.1,G,h⟩⟩
      obtain ⟨⟨r,B⟩,hr,maxr⟩ := R.exists_max_image Prod.fst ex
      obtain ⟨G,hG⟩ := (mem_filter.mp hr).2
      change bad W r G at hG
      have pg : 1 ≤ ∑ j ∈ G, rate r j := by
        have h := pay (r,G.image t) hG.1
        dsimp only at h
        rw [sum_image hG.2.1] at h
        exact h
      have ne : G.Nonempty := by
        by_contra z
        simp [not_nonempty_iff_eq_empty.mp z] at pg
        norm_num at pg
      obtain ⟨T,ht⟩ := hG.2.2.1
      obtain ⟨c,hc⟩ : (T \ W).Nonempty := by
        obtain ⟨j,hj⟩ := ne
        apply sdiff_nonempty.mpr
        intro sub
        exact (hG.2.2.2 j hj).not_ge ((ht j hj).2.trans
          (Nat.add_le_add_left (card_le_card (subset_inter (ht j hj).1 sub)) _))
      obtain ⟨ct,cw⟩ := mem_sdiff.mp hc
      let W' := insert c W
      have next : W'.card = W.card + 1 := card_insert_of_notMem cw
      have wc : W'.card ≤ Fintype.card C := card_le_univ _
      have sub : W ⊆ W' := subset_insert _ _
      let debit := fun j => if j ∈ G then rate r j else 0
      let q' := fun j => q j - debit j
      have rp (l : ℕ) (j : I) : 0 ≤ rate l j := div_nonneg (pos _) (by positivity)
      have nn' (j : I) : 0 ≤ q' j := by
        apply sub_nonneg.mpr
        unfold debit
        split
        · rename_i hj
          have ge : (1 : ℚ) ≤ (r : ℚ) - u (t j) - (A j ∩ W).card := by
            have l : (u (t j) : ℚ) + (A j ∩ W).card + 1 ≤ r := by
              exact_mod_cast (hG.2.2.2 j hj)
            linarith
          exact (le_mul_of_one_le_left (rp r j) ge).trans (fund r G hG j hj)
        · exact nn j
      have paid (l F) (h : bad W' l F) (j : I) (hj : j ∈ F) :
          ((l : ℚ) - u (t j) - (A j ∩ W').card) * rate l j ≤ q' j := by
        have more (i : I) : (A i ∩ W).card ≤ (A i ∩ W').card :=
          card_le_card (inter_subset_inter_left sub)
        have back : bad W l F :=
          ⟨h.1,h.2.1,h.2.2.1,fun i hi => lt_of_le_of_lt
            (Nat.add_le_add_left (more i) _) (h.2.2.2 i hi)⟩
        have ceiling : l ≤ r := maxr _ (mem_filter.mpr ⟨back.1,F,back⟩)
        have old := fund l F back j hj
        unfold q' debit
        split
        · rename_i jg
          have cin : c ∈ A j := (ht j jg).1 ct
          have step : (A j ∩ W').card = (A j ∩ W).card + 1 := by
            rw [show A j ∩ W' = insert c (A j ∩ W) by ext x; simp [W']; grind,
              card_insert_of_notMem (fun mem => cw (mem_inter.mp mem).2)]
          have sm : rate r j ≤ rate l j :=
            div_le_div_of_nonneg_left (pos _) (by
              exact_mod_cast Nat.sub_pos_of_lt (show u (t j) < l from
                lt_of_le_of_lt (Nat.le_add_right _ _) (h.2.2.2 j hj)))
              (by exact_mod_cast Nat.sub_le_sub_right ceiling (u (t j)))
          rw [step,Nat.cast_add,Nat.cast_one]
          linarith only [sm,old]
        · rw [sub_zero]
          exact le_trans (mul_le_mul_of_nonneg_right
            (sub_le_sub_left (by exact_mod_cast more j) _) (rp l j)) old
      obtain ⟨V,pv,good⟩ := ih (b-1) (by omega) W' q' (by omega) nn' paid
      refine ⟨V,pv.trans ?_,good⟩
      have total : 1 ≤ ∑ j, debit j := by
        unfold debit
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
        exact pg
      unfold q'
      rw [sum_sub_distrib,next,Nat.cast_add,Nat.cast_one]
      linarith only [total]
  have start (r G) (h : bad ∅ r G) (j : I) (hj : j ∈ G) :
      ((r : ℚ) - u (t j) - (A j ∩ ∅).card) * rate r j ≤ p (t j) := by
    have hu : u (t j) < r := lt_of_le_of_lt (Nat.le_add_right _ _) (h.2.2.2 j hj)
    have ht : (u (t j) : ℚ) < r := by exact_mod_cast hu
    simp only [inter_empty,card_empty,Nat.cast_zero,sub_zero,rate,Nat.cast_sub hu.le]
    rw [mul_div_cancel₀ _ (sub_pos.mpr ht).ne']
  obtain ⟨W,hW,ok⟩ := aux (Fintype.card C) ∅ (fun j => p (t j))
    (by simp) (fun j => pos _) start
  refine ⟨W,by simpa using hW,?_⟩
  intro r G ed inj ht
  by_contra! none
  exact ok r G ⟨ed,inj,ht,none⟩

end EJRLocal

theorem ejr_local_credit_criterion {k : ℕ} (u : Fin k → ℕ) (p : Fin k → ℚ)
    (pos : ∀ i, 0 ≤ p i) (D : Finset (ℕ × Finset (Fin k)))
    (under : ∀ e ∈ D, ∀ i ∈ e.2, u i < e.1) :
    (∀ e ∈ D, 1 ≤ ∑ i ∈ e.2, p i / ((e.1-u i : ℕ) : ℚ)) ↔
    ∀ (I C : Type) [Fintype I] [Fintype C] [DecidableEq C]
      (t : I → Fin k) (A : I → Finset C),
    ∃ W : Finset C, (W.card : ℚ) ≤ ∑ j, p (t j) ∧
      ∀ (r : ℕ) (G : Finset I), (r, G.image t) ∈ D → Set.InjOn t (G : Set I) →
        (∃ T : Finset C, ∀ j ∈ G, T ⊆ A j ∧ r ≤ u (t j) + T.card) →
        ∃ j ∈ G, r ≤ u (t j) + (A j ∩ W).card := by
  classical
  constructor
  · intro pay I C fi fc dc t A
    exact EJRLocal.suffice u p pos D pay I C t A
  intro win e ed
  obtain ⟨r,G⟩ := e
  let d := fun i : Fin k => r - u i
  have gt : ∀ i ∈ G, 0 < d i := fun i hi => Nat.sub_pos_of_lt (under _ ed i hi)
  let L := ∏ i ∈ G, d i
  have lp : 0 < L := prod_pos gt
  let N (i : ↥G) := L / d i
  have num (i : ↥G) : N i * d i = L := Nat.div_mul_cancel (dvd_prod_of_mem d i.property)
  let V := Σ i : ↥G, Fin (N i)
  let B := (i : ↥G) → Fin (N i)
  let C := B × Fin r
  let t : V → Fin k := fun j => j.1.val
  let A : V → Finset C := fun j => univ.filter fun c => c.1 j.1 = j.2
  obtain ⟨W,wc,ok⟩ := win V C t A
  have hit (f : B) : ∃ i : ↥G, d i ≤ (A ⟨i,f i⟩ ∩ W).card := by
    let a : ↥G → V := fun i => ⟨i,f i⟩
    let H := G.attach.image a
    have tags : H.image t = G := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact j.1.property
      · intro hx
        exact mem_image.mpr ⟨a ⟨x,hx⟩,mem_image.mpr ⟨⟨x,hx⟩,mem_attach _ _,rfl⟩,rfl⟩
    have inj : Set.InjOn t (H : Set V) := by
      intro j hj l hl eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      obtain ⟨b,_,rfl⟩ := mem_image.mp hl
      exact congrArg a (Subtype.ext eq)
    let T := (univ : Finset (Fin r)).image fun j => (f,j)
    have nt : T.card = r := by
      unfold T
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        card_univ,Fintype.card_fin]
    have share (j : V) (hj : j ∈ H) : T ⊆ A j ∧ r ≤ u (t j) + T.card := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      refine ⟨?_,by omega⟩
      intro c hc
      obtain ⟨l,_,rfl⟩ := mem_image.mp hc
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    obtain ⟨j,hj,high⟩ := ok r H (by rw [tags]; exact ed) inj ⟨T,share⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact ⟨i,Nat.sub_le_iff_le_add'.mpr high⟩
  have layer : ∃ i : ↥G, ∀ j : Fin (N i), d i ≤ (A ⟨i,j⟩ ∩ W).card := by
    by_contra! miss
    choose f hf using miss
    obtain ⟨i,hi⟩ := hit f
    exact (hf i).not_ge hi
  obtain ⟨i,hi⟩ := layer
  have lower : L ≤ W.card := by
    calc
      L = ∑ _j : Fin (N i), d i := by simp [num]
      _ ≤ ∑ j : Fin (N i), (A ⟨i,j⟩ ∩ W).card := sum_le_sum fun j _ => hi j
      _ = W.card := by
        rw [card_eq_sum_card_fiberwise (f := fun c : C => c.1 i) (s := W)
          (t := univ) (fun _ _ => mem_univ _)]
        apply sum_congr rfl
        intro j _
        congr 1
        ext c
        simp [A,and_comm]
  have upper : ∑ j : V, p (t j) = (L : ℚ) * ∑ i ∈ G, p i / (d i : ℚ) := by
    rw [Fintype.sum_sigma,Finset.mul_sum,← Finset.sum_attach G]
    apply sum_congr (by simp)
    intro j _
    simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hd : (d j : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast gt j j.property)
    have idn : (N j : ℚ) * d j = L := by exact_mod_cast num j
    rw [← idn]
    field_simp
  have lq : 0 < (L : ℚ) := by exact_mod_cast lp
  rw [upper] at wc
  apply le_of_mul_le_mul_left _ lq
  rw [mul_one]
  exact le_trans (by exact_mod_cast lower) wc
