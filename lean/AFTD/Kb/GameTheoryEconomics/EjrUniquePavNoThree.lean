import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_unique_pav_no_three

Topic: social_choice   Node: 5fc12d7bd4d6

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Sharpness of the upper end of ejr_pav_four_window. AFTD experiment 83415. See arXiv:1407.8269 Theorem 10 for EJR at the optimizing size.

Some approval profile with 77 voters and 19 candidates has a committee W satisfying EJR at size 11. W has strictly higher sum over voters of the harmonic number of their approved winner count than every other size-11 committee. There is no size-14 EJR committee containing W.
-/

open Finset
namespace EJRStrict

private def seat : (Fin 11 ⊕ (Fin 4 × Fin 2)) ≃ Fin 19 :=
  (Equiv.sumCongr (Equiv.refl (Fin 11))
    (finProdFinEquiv : (Fin 4 × Fin 2) ≃ Fin 8)).trans
      (finSumFinEquiv : (Fin 11 ⊕ Fin 8) ≃ Fin 19)

private def voter : (Fin 33 ⊕ (Fin 4 × Fin 11)) ≃ Fin 77 :=
  (Equiv.sumCongr (Equiv.refl (Fin 33))
    (finProdFinEquiv : (Fin 4 × Fin 11) ≃ Fin 44)).trans
      (finSumFinEquiv : (Fin 33 ⊕ Fin 44) ≃ Fin 77)

private def base (i : Fin 11) := seat (.inl i)
private def extra (j : Fin 4) (x : Fin 2) := seat (.inr (j,x))
private def bases := univ.image base
private def twin (j : Fin 4) := univ.image (extra j)
private def bloc (j : Fin 4) := univ.image fun i : Fin 11 => voter (.inr (j,i))

private def ballots (i : Fin 77) : Finset (Fin 19) :=
  Sum.elim (fun _ => bases) (fun z : Fin 4 × Fin 11 => insert (base z.2) (twin z.1))
    (voter.symm i)

private lemma left_ballot (i : Fin 33) : ballots (voter (.inl i)) = bases := by
  simp [ballots]

private lemma right_ballot (j : Fin 4) (i : Fin 11) :
    ballots (voter (.inr (j,i))) = insert (base i) (twin j) := by
  simp [ballots]

private lemma base_inj : Function.Injective base := by
  intro i j h
  exact Sum.inl.inj (seat.injective h)

private lemma extra_inj (j : Fin 4) : Function.Injective (extra j) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inr.inj (seat.injective h))

private lemma base_size : bases.card = 11 := by
  rw [bases, card_image_of_injective _ base_inj, card_univ, Fintype.card_fin]

private lemma twin_size (j : Fin 4) : (twin j).card = 2 := by
  rw [twin, card_image_of_injective _ (extra_inj j), card_univ, Fintype.card_fin]

private lemma bloc_size (j : Fin 4) : (bloc j).card = 11 := by
  have inj : Function.Injective (fun i : Fin 11 => voter (.inr (j,i))) := by
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj (voter.injective h))
  rw [bloc, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma has_base (i : Fin 11) : base i ∈ bases :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

private lemma outside (i : Fin 11) (j : Fin 4) : base i ∉ twin j := by
  intro h
  obtain ⟨x,_,he⟩ := mem_image.mp h
  have : (Sum.inr (j,x) : Fin 11 ⊕ (Fin 4 × Fin 2)) = Sum.inl i := seat.injective he
  cases this

private lemma separate {j l : Fin 4} {c : Fin 19} (h : c ∈ twin j) (g : c ∈ twin l) :
    j = l := by
  obtain ⟨x,_,hx⟩ := mem_image.mp h
  obtain ⟨y,_,hy⟩ := mem_image.mp g
  exact congrArg Prod.fst (Sum.inr.inj (seat.injective (hx.trans hy.symm)))

private lemma clean (j : Fin 4) : twin j ∩ bases = ∅ := by
  apply eq_empty_of_forall_notMem
  intro c h
  obtain ⟨hc,bc⟩ := mem_inter.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp bc
  exact outside i j hc

private def countBase (B : Finset (Fin 19)) := (bases ∩ B).card
private def countExtra (B : Finset (Fin 19)) (j : Fin 4) := (twin j ∩ B).card

private lemma count_le (B : Finset (Fin 19)) (j : Fin 4) : countExtra B j ≤ 2 :=
  (card_le_card (inter_subset_left (s₁ := twin j) (s₂ := B))).trans (twin_size j).le

private lemma image_hits {α : Type} [Fintype α] (f : α → Fin 19)
    (inj : Function.Injective f) (B : Finset (Fin 19)) :
    (univ.image f ∩ B).card = ∑ i, if f i ∈ B then 1 else (0 : ℕ) := by
  rw [← filter_mem_eq_inter, card_filter, sum_image inj.injOn]

private lemma counts (B : Finset (Fin 19)) : countBase B + ∑ j, countExtra B j = B.card := by
  have h := seat.sum_comp (fun c => if c ∈ B then 1 else (0 : ℕ))
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  have r : (∑ c : Fin 19, if c ∈ B then 1 else (0 : ℕ)) = B.card := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [r] at h
  have t (j : Fin 4) : countExtra B j = ∑ i, if extra j i ∈ B then 1 else (0 : ℕ) :=
    image_hits _ (extra_inj j) B
  simp_rw [t]
  rw [countBase, bases, image_hits base base_inj]
  exact h

private lemma hits (B : Finset (Fin 19)) (j : Fin 4) (i : Fin 11) (hi : base i ∈ B) :
    (ballots (voter (.inr (j,i))) ∩ B).card = countExtra B j + 1 := by
  rw [right_ballot, insert_inter_of_mem hi, countExtra]
  apply card_insert_of_notMem
  exact fun h => outside i j (mem_inter.mp h).1

private lemma base_hits (j : Fin 4) (i : Fin 11) :
    (ballots (voter (.inr (j,i))) ∩ bases).card = 1 := by
  rw [hits _ _ _ (has_base i), countExtra, clean, card_empty]

private lemma base_ejr : is_ejr_committee ballots 11 bases := by
  refine ⟨base_size,?_⟩
  intro r hr G gc
  have sz : r * 77 ≤ G.card * 11 := gc.1
  have full : G.card ≤ 77 := by simpa using card_le_univ G
  have small : r ≤ 11 := by omega
  by_contra bad
  have low (v : Fin 77) (hv : v ∈ G) : (ballots v ∩ bases).card < r :=
    lt_of_not_ge fun h => bad ⟨v,hv,h⟩
  have right (v : Fin 77) (hv : v ∈ G) :
      ∃ j : Fin 4, ∃ i : Fin 11, v = voter (.inr (j,i)) := by
    obtain ⟨x,rfl⟩ := voter.surjective v
    rcases x with x | ⟨j,i⟩
    · have h := low _ hv
      rw [left_ballot, inter_self, base_size] at h
      omega
    · exact ⟨j,i,rfl⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨j,i,rfl⟩ := right v hv
  have big := low _ hv
  rw [base_hits] at big
  have same : G ⊆ bloc j := by
    intro v h
    obtain ⟨l,b,rfl⟩ := right v h
    have eq : j = l := by
      by_contra ne
      have sub : (univ.filter fun c => ∀ u ∈ G, c ∈ ballots u) ⊆
          ({base i} : Finset (Fin 19)) := by
        intro c hc
        have a := (mem_filter.mp hc).2 _ hv
        have d := (mem_filter.mp hc).2 _ h
        rw [right_ballot, mem_insert] at a d
        rcases a with e | a
        · exact mem_singleton.mpr e
        rcases d with e | d
        · subst c
          exact (outside b j a).elim
        exact (ne (separate a d)).elim
      have one := gc.2.trans (card_le_card sub)
      rw [card_singleton] at one
      omega
    subst l
    exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  have q := card_le_card same
  rw [bloc_size] at q
  omega

private lemma blocked : ¬ ∃ V, bases ⊆ V ∧ is_ejr_committee ballots 14 V := by
  rintro ⟨V,hV,sz,good⟩
  have rep (j : Fin 4) : 1 ≤ countExtra V j := by
    have coh : is_ejr_cohesive_group ballots 14 2 (bloc j) := by
      constructor
      · rw [bloc_size]
      · rw [← twin_size j]
        apply card_le_card
        intro c hc
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        intro v hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        rw [right_ballot]
        exact mem_insert_of_mem hc
    obtain ⟨v,hv,h⟩ := good 2 (by decide) _ coh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [hits V j i (hV (has_base i))] at h
    omega
  have q : (∑ _j : Fin 4, (1 : ℕ)) ≤ ∑ j, countExtra V j :=
    sum_le_sum fun j _ => rep j
  norm_num at q
  have z := counts V
  rw [countBase, inter_eq_left.mpr hV, base_size, sz] at z
  omega

private noncomputable def row (p x : ℕ) : ℚ :=
  (p : ℚ) * harmonic (x+1) + (11 - (p : ℚ)) * harmonic x

private lemma row_score (B : Finset (Fin 19)) (j : Fin 4) :
    (∑ i : Fin 11, harmonic (ballots (voter (.inr (j,i))) ∩ B).card) =
      row (countBase B) (countExtra B j) := by
  have z : (∑ i : Fin 11, if base i ∈ B then (1 : ℚ) else 0) = (countBase B : ℚ) := by
    rw [countBase, bases, image_hits base base_inj]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have point (i : Fin 11) :
      harmonic (ballots (voter (.inr (j,i))) ∩ B).card =
      harmonic (countExtra B j) + (if base i ∈ B then (1 : ℚ) else 0) *
        (harmonic (countExtra B j + 1) - harmonic (countExtra B j)) := by
    by_cases h : base i ∈ B
    · rw [hits B j i h, if_pos h]
      ring
    · simp only [right_ballot, insert_inter_of_notMem h, if_neg h, zero_mul, add_zero, countExtra]
  simp_rw [point]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul, z, row]
  ring

private lemma score (B : Finset (Fin 19)) :
    (∑ v, harmonic (ballots v ∩ B).card) =
      33 * harmonic (countBase B) + ∑ j, row (countBase B) (countExtra B j) := by
  rw [← voter.sum_comp (fun v => harmonic (ballots v ∩ B).card),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [left_ballot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, row_score]
    <;> norm_num [countBase]

private lemma score_base : (∑ v, harmonic (ballots v ∩ bases).card) =
    33 * harmonic 11 + 44 := by
  have e (j : Fin 4) : countExtra bases j = 0 := by rw [countExtra, clean, card_empty]
  rw [score]
  simp only [e, countBase, inter_self, base_size, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, row]
  norm_num [harmonic, sum_range_succ]

private lemma row_bounds (p x : ℕ) (hp : p ≤ 11) (hx : x ≤ 2) :
    row p x ≤ (p : ℚ) + (11 - (p : ℚ) / 2) * x ∧
    row p x ≤ 11 / 2 + 2 * (p : ℚ) / 3 + (11 / 2 - (p : ℚ) / 6) * x := by
  have a : (0 : ℚ) ≤ p := Nat.cast_nonneg p
  have b : (p : ℚ) ≤ 11 := by exact_mod_cast hp
  constructor <;> interval_cases x <;> norm_num [row, harmonic, sum_range_succ] <;> linarith

private lemma sum_bound (B : Finset (Fin 19)) (size : B.card = 11) (a b : ℚ)
    (h : ∀ j, row (countBase B) (countExtra B j) ≤ a + b * (countExtra B j : ℚ)) :
    (∑ j, row (countBase B) (countExtra B j)) ≤ 4 * a + b * (11 - (countBase B : ℚ)) := by
  have total := counts B
  rw [size] at total
  have tt : (countBase B : ℚ) + ∑ j, (countExtra B j : ℚ) = 11 := by
    exact_mod_cast total
  calc
    _ ≤ ∑ j, (a + b * (countExtra B j : ℚ)) := sum_le_sum fun j _ => h j
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum, show (∑ j, (countExtra B j : ℚ)) = 11 - (countBase B : ℚ) by linarith]
      norm_num

set_option maxHeartbeats 1800000 in
private lemma strict_arithmetic (p : ℕ) (lo : 3 ≤ p) (hi : p ≤ 10) :
    (33 : ℚ) * harmonic p + (4 * (p : ℚ) + (11 - (p : ℚ) / 2) * (11 - (p : ℚ))) <
      33 * harmonic 11 + 44 ∨
    (33 : ℚ) * harmonic p +
      (4 * (11 / 2 + 2 * (p : ℚ) / 3) + (11 / 2 - (p : ℚ) / 6) * (11 - (p : ℚ))) <
      33 * harmonic 11 + 44 := by
  interval_cases p <;> norm_num [harmonic, sum_range_succ]

private lemma strict_max (B : Finset (Fin 19)) (sz : B.card = 11) (ne : B ≠ bases) :
    (∑ i, harmonic (ballots i ∩ B).card) < ∑ i, harmonic (ballots i ∩ bases).card := by
  have t := counts B
  rw [sz] at t
  have q : (∑ j, countExtra B j) ≤ ∑ _j : Fin 4, (2 : ℕ) :=
    sum_le_sum fun j _ => count_le B j
  norm_num at q
  have lo : 3 ≤ countBase B := by omega
  have hi : countBase B ≤ 10 := by
    by_contra! h
    unfold countBase at h
    have x : bases ∩ B = B := eq_of_subset_of_card_le inter_subset_right (sz.le.trans h)
    have y : bases ∩ B = bases :=
      eq_of_subset_of_card_le inter_subset_left (base_size.le.trans h)
    exact ne (x.symm.trans y)
  have lim (j : Fin 4) := row_bounds (countBase B) (countExtra B j) (by omega) (count_le B j)
  rw [score_base, score]
  rcases strict_arithmetic (countBase B) lo hi with a | b
  · exact lt_of_le_of_lt (add_le_add (le_refl _) (sum_bound B sz _ _ (fun j => (lim j).1))) a
  · exact lt_of_le_of_lt (add_le_add (le_refl _) (sum_bound B sz _ _ (fun j => (lim j).2))) b

end EJRStrict

open EJRStrict in

theorem ejr_unique_pav_no_three :
    ∃ (A : Fin 77 → Finset (Fin 19)) (W : Finset (Fin 19)),
      is_ejr_committee A 11 W ∧
      (∀ B : Finset (Fin 19), B.card = 11 → B ≠ W →
        (∑ i, harmonic (A i ∩ B).card) < ∑ i, harmonic (A i ∩ W).card) ∧
      ¬ ∃ V, W ⊆ V ∧ is_ejr_committee A 14 V := by
  exact ⟨ballots,bases,base_ejr,strict_max,blocked⟩
