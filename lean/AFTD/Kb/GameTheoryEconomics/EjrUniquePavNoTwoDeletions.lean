import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_unique_pav_no_two_deletions

Topic: social_choice   Node: 2f523154e47a

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Sharpness of the lower end of ejr_pav_four_window. AFTD experiment 83436 used unordered pairs. The proof uses ordered pairs with diagonals, so every candidate outside the first nine still serves at most two of the nine single voters.

For some number m of candidates there is an approval profile with 14 voters and a size-9 committee W whose sum over voters of the harmonic number of their approved winner count strictly exceeds that of every other size-9 committee. Every seven-element subset U of W has a 1-cohesive voter group at size seven all of whose members approve zero members of U.
-/

open Finset
namespace EJRBack

private def seat : (Fin 9 ⊕ (Fin 9 × Fin 9)) ≃ Fin 90 :=
  (Equiv.sumCongr (Equiv.refl (Fin 9))
    (finProdFinEquiv : (Fin 9 × Fin 9) ≃ Fin 81)).trans
      (finSumFinEquiv : (Fin 9 ⊕ Fin 81) ≃ Fin 90)

private def voter : (Fin 5 ⊕ Fin 9) ≃ Fin 14 := finSumFinEquiv
private def base (i : Fin 9) := seat (.inl i)
private def bases := univ.image base

private def supporters (c : Fin 90) : Finset (Fin 9) :=
  Sum.elim (fun i => {i}) (fun z : Fin 9 × Fin 9 => {z.1,z.2}) (seat.symm c)

private def incident (i : Fin 9) := univ.filter fun c => i ∈ supporters c

private def ballots (v : Fin 14) : Finset (Fin 90) :=
  Sum.elim (fun _ => bases) incident (voter.symm v)

private lemma first (i : Fin 5) : ballots (voter (.inl i)) = bases := by
  simp [ballots]

private lemma second (i : Fin 9) : ballots (voter (.inr i)) = incident i := by
  simp [ballots]

private lemma size : bases.card = 9 := by
  have inj : Function.Injective base := by
    intro a b h
    exact Sum.inl.inj (seat.injective h)
  rw [bases, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma own (i : Fin 9) : incident i ∩ bases = {base i} := by
  ext c
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    have e : i = j := by simpa [supporters, base] using (mem_filter.mp a).2
    rw [e]
  · rintro rfl
    exact ⟨mem_filter.mpr ⟨mem_univ _,by simp [supporters, base]⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

private lemma capacity (c : Fin 90) :
    (supporters c).card + (if c ∈ bases then 1 else 0) ≤ 2 := by
  by_cases h : c ∈ bases
  · rw [if_pos h]
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [supporters, base]
  rw [if_neg h, add_zero]
  obtain ⟨x,rfl⟩ := seat.surjective c
  rcases x with i | ⟨i,j⟩
  · simp [supporters]
  · simpa only [supporters, Equiv.symm_apply_apply, Sum.elim_inr] using
      (card_le_two : ({i,j} : Finset (Fin 9)).card ≤ 2)

private lemma total (B : Finset (Fin 90)) :
    (∑ i, (incident i ∩ B).card) + (bases ∩ B).card ≤ B.card * 2 := by
  have hits (i : Fin 9) :
      (incident i ∩ B).card = ∑ c ∈ B, if i ∈ supporters c then 1 else (0 : ℕ) := by
    have eq : incident i ∩ B = B.filter (fun c => i ∈ supporters c) := by
      ext c
      simp [incident, and_comm]
    rw [eq,card_filter]
  have col (c : Fin 90) :
      (∑ i : Fin 9, if i ∈ supporters c then 1 else (0 : ℕ)) = (supporters c).card := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have h : ∑ c ∈ B, ((supporters c).card + (if c ∈ bases then 1 else 0)) ≤
      ∑ _c ∈ B, (2 : ℕ) := sum_le_sum fun c _ => capacity c
  rw [sum_add_distrib, ← card_filter, filter_mem_eq_inter, inter_comm B bases,
    sum_const, smul_eq_mul] at h
  simp_rw [hits]
  rw [sum_comm]
  simp_rw [col]
  exact h

private lemma formula (B : Finset (Fin 90)) :
    (∑ i, harmonic (ballots i ∩ B).card) =
      5 * harmonic (bases ∩ B).card + ∑ i, harmonic (incident i ∩ B).card := by
  rw [← voter.sum_comp (fun i => harmonic (ballots i ∩ B).card), Fintype.sum_sum_type]
  simp only [first, second, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    <;> norm_num

private lemma at_bases : (∑ i, harmonic (ballots i ∩ bases).card) = 5 * harmonic 9 + 9 := by
  rw [formula, inter_self, size]
  simp only [own, card_singleton, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  <;> norm_num [harmonic, sum_range_succ]

private lemma linear (n : ℕ) : 2 * harmonic n ≤ (n : ℚ) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [harmonic_succ]
    by_cases h : n = 0
    · subst n
      norm_num
    have d : (2 : ℚ) ≤ (↑(n+1 : ℕ) : ℚ) := by
      exact_mod_cast (show 2 ≤ n+1 by omega)
    have e : (↑(n+1 : ℕ) : ℚ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) d
    push_cast at e ⊢
    linarith

set_option maxHeartbeats 1200000 in
private lemma loss (n : ℕ) (hn : n ≤ 8) :
    9 - (n : ℚ) < 10 * (harmonic 9 - harmonic n) := by
  interval_cases n <;> norm_num [harmonic, sum_range_succ]

private lemma unique (B : Finset (Fin 90)) (sz : B.card = 9) (ne : B ≠ bases) :
    (∑ i, harmonic (ballots i ∩ B).card) < ∑ i, harmonic (ballots i ∩ bases).card := by
  have few : (bases ∩ B).card ≤ 8 := by
    by_contra! h
    have ge : 9 ≤ (bases ∩ B).card := by omega
    have p : bases ∩ B = B := eq_of_subset_of_card_le inter_subset_right (sz.le.trans ge)
    have q : bases ∩ B = bases := eq_of_subset_of_card_le inter_subset_left (size.le.trans ge)
    exact ne (p.symm.trans q)
  have counts := total B
  rw [sz] at counts
  have countsQ : (∑ i, ((incident i ∩ B).card : ℚ)) + ((bases ∩ B).card : ℚ) ≤ 9 * 2 := by
    exact_mod_cast counts
  have l : (∑ i, 2 * harmonic (incident i ∩ B).card) ≤
      ∑ i, (((incident i ∩ B).card : ℚ) + 1) :=
    sum_le_sum fun i _ => linear _
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at l
  norm_num at l
  rw [at_bases, formula]
  linarith only [countsQ, l, loss _ few]

private lemma no_hit (U : Finset (Fin 90)) (sub : U ⊆ bases) (i : Fin 9)
    (no : base i ∉ U) : (ballots (voter (.inr i)) ∩ U).card = 0 := by
  rw [second, card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro c h
  obtain ⟨a,b⟩ := mem_inter.mp h
  have t : c ∈ incident i ∩ bases := mem_inter.mpr ⟨a, sub b⟩
  rw [own, mem_singleton] at t
  exact no (t ▸ b)

private lemma obstruction (U : Finset (Fin 90)) (sub : U ⊆ bases) (sz : U.card = 7) :
    ∃ G, is_ejr_cohesive_group ballots 7 1 G ∧ ∀ v ∈ G, (ballots v ∩ U).card = 0 := by
  have h : 1 < (bases \ U).card := by
    rw [card_sdiff_of_subset sub, size, sz]
    decide
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp h
  obtain ⟨am,an⟩ := mem_sdiff.mp ha
  obtain ⟨bm,bn⟩ := mem_sdiff.mp hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp am
  obtain ⟨j,_,rfl⟩ := mem_image.mp bm
  have dist : voter (.inr i) ≠ voter (.inr j) :=
    fun eq => ne (congrArg base (Sum.inr.inj (voter.injective eq)))
  let G : Finset (Fin 14) := {voter (.inr i),voter (.inr j)}
  have gs : G.card = 2 := by
    change (insert (voter (.inr i)) ({voter (.inr j)} : Finset (Fin 14))).card = 2
    have dn : voter (.inr i) ∉ ({voter (.inr j)} : Finset (Fin 14)) := by simpa using dist
    rw [card_insert_of_notMem dn, card_singleton]
  refine ⟨G, ⟨?_,?_⟩,?_⟩
  · rw [gs]
  · apply card_pos.mpr
    refine ⟨seat (.inr (i,j)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro v hv
    simp only [G, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> rw [second] <;> exact mem_filter.mpr ⟨mem_univ _,by simp [supporters]⟩
  · intro v hv
    simp only [G, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact no_hit U sub i an
    · exact no_hit U sub j bn

end EJRBack

theorem ejr_unique_pav_no_two_deletions :
    ∃ (m : ℕ) (A : Fin 14 → Finset (Fin m)) (W : Finset (Fin m)), W.card = 9 ∧
      (∀ B : Finset (Fin m), B.card = 9 → B ≠ W →
        (∑ i, harmonic (A i ∩ B).card) < ∑ i, harmonic (A i ∩ W).card) ∧
      ∀ U ⊆ W, U.card = 7 →
        ∃ G, is_ejr_cohesive_group A 7 1 G ∧ ∀ i ∈ G, (A i ∩ U).card = 0 := by
  exact ⟨90,EJRBack.ballots,EJRBack.bases,EJRBack.size,EJRBack.unique,EJRBack.obstruction⟩
