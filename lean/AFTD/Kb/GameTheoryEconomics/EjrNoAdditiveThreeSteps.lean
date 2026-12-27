import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_no_additive_three_steps

Topic: social_choice   Node: d7931634437d

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. AFTD experiment 83437, building on 83415. See arXiv:1407.8269 Theorem 10 on harmonic scores for EJR. This tests whether a different common voter score can extend the forward guarantee of ejr_pav_four_window.

For every function f from the natural numbers to the real numbers with f(0) < f(1), some approval profile A on 38,556 voters and 26 candidates has no committee W satisfying all three conditions. W must satisfy EJR at size 18, maximize the sum over voters of f applied to the number of members of W they approve among all size-18 committees, and be contained in some size-21 committee satisfying EJR.
-/

namespace EJRParty
open Finset

private def alt : Finset (Fin 26) := univ.filter fun c => c.val < 18
private def enlarged : Finset (Fin 26) := univ.filter fun c => c.val < 19

private def singles (j : Fin 17) : Finset (Fin 26) := {⟨j.val, by omega⟩}
private def pairs (j : Fin 9) : Finset (Fin 26) :=
  {⟨2*j.val, by omega⟩, ⟨2*j.val+1, by omega⟩}
private def triples (j : Fin 6) : Finset (Fin 26) :=
  {⟨3*j.val, by omega⟩, ⟨3*j.val+1, by omega⟩, ⟨3*j.val+2, by omega⟩}

set_option maxHeartbeats 1200000 in
private theorem trade (f : ℕ → ℝ)
    (good : ∀ A : Fin 38556 → Finset (Fin 26), ∃ W, is_ejr_committee A 18 W ∧
      ∀ B : Finset (Fin 26), B.card = 18 →
        (∑ i, f (A i ∩ B).card) ≤ ∑ i, f (A i ∩ W).card)
    (u v g r d : ℕ) (S : Finset (Fin 26)) (B : Fin g → Finset (Fin 26))
    (total : u + g*v = 38556) (quota : (r+1)*38556 ≤ u*18)
    (sizeS : S.card = r+1) (pickS : (S ∩ alt).card = r)
    (blocks : ∀ j, (B j).card = d+1 ∧ B j ⊆ alt)
    (cover : ∀ c ∈ enlarged, c ∈ S ∨ ∃ j, c ∈ B j)
    (low : ∀ z ≤ d, f z ≤ f d) (up : f d ≤ f (d+1)) :
    (v : ℝ) * (f (d+1) - f d) ≤ (u : ℝ) * (f (r+1) - f r) := by
  classical
  let e : (Fin u ⊕ (Fin g × Fin v)) ≃ Fin 38556 :=
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using total)
  let A : Fin 38556 → Finset (Fin 26) :=
    fun i => Sum.elim (fun _ => S) (fun z : Fin g × Fin v => B z.1) (e.symm i)
  have minor (i : Fin u) : A (e (.inl i)) = S := by simp [A]
  have major (z : Fin g × Fin v) : A (e (.inr z)) = B z.1 := by simp [A]
  have score (T : Finset (Fin 26)) :
      (∑ i, f (A i ∩ T).card) =
        (u : ℝ)*f (S ∩ T).card + ∑ j, (v : ℝ)*f (B j ∩ T).card := by
    rw [← e.sum_comp (fun i => f (A i ∩ T).card), Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [minor, major, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨W, ej, opt⟩ := good A
  let G : Finset (Fin 38556) := univ.image fun i : Fin u => e (.inl i)
  have same (i : Fin 38556) (hi : i ∈ G) : A i = S := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact minor j
  have hg : is_ejr_cohesive_group A 18 (r+1) G := by
    constructor
    · have inj : Function.Injective (fun i : Fin u => e (.inl i)) := by
        intro a b h
        exact Sum.inl.inj (e.injective h)
      have eq : G.card = u := by
        unfold G
        rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
      rw [eq]
      exact quota
    · refine sizeS.ge.trans (card_le_card ?_)
      intro c hc
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro i hi
      rw [same i hi]
      exact hc
  obtain ⟨i, hi, paid⟩ := ej.2 (r+1) (by omega) G hg
  rw [same i hi] at paid
  have full : S ∩ W = S :=
    eq_of_subset_of_card_le inter_subset_left (sizeS.le.trans paid)
  have missing : ∃ j, (B j ∩ W).card ≤ d := by
    by_contra! all
    have sub : enlarged ⊆ W := by
      intro c hc
      rcases cover c hc with hs | ⟨j,hb⟩
      · exact (mem_inter.mp (show c ∈ S ∩ W by rw [full]; exact hs)).2
      · have eq : B j ∩ W = B j := eq_of_subset_of_card_le inter_subset_left
          ((blocks j).1.le.trans (Nat.succ_le_of_lt (all j)))
        exact (mem_inter.mp (show c ∈ B j ∩ W by rw [eq]; exact hb)).2
    have bad := card_le_card sub
    rw [ej.1, show enlarged.card = 19 by decide] at bad
    omega
  obtain ⟨j,hj⟩ := missing
  have atAlt (k : Fin g) : (B k ∩ alt).card = d+1 := by
    rw [inter_eq_left.mpr (blocks k).2, (blocks k).1]
  have diff : (v : ℝ) * (f (d+1) - f d) ≤
      ∑ k, ((v : ℝ) * f (B k ∩ alt).card - (v : ℝ) * f (B k ∩ W).card) := by
    refine le_trans ?_ (single_le_sum
      (f := fun k => (v : ℝ) * f (B k ∩ alt).card - (v : ℝ) * f (B k ∩ W).card)
      ?_ (mem_univ j))
    · rw [atAlt, mul_sub]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (low _ hj) (Nat.cast_nonneg v)) _
    · intro k _
      rw [atAlt]
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg v)
      have bound : (B k ∩ W).card ≤ d+1 :=
        (card_le_card inter_subset_left).trans (blocks k).1.le
      by_cases heq : (B k ∩ W).card = d+1
      · exact (congrArg f heq).le
      exact (low _ (by omega)).trans up
  have better := opt alt (by decide)
  rw [score, score, full, sizeS, pickS] at better
  rw [sum_sub_distrib, mul_sub] at diff
  rw [mul_sub, mul_sub]
  linarith only [better, diff]

set_option maxHeartbeats 3000000 in
theorem force (f : ℕ → ℝ) (p : 0 < f 1 - f 0)
    (good : ∀ A : Fin 38556 → Finset (Fin 26), ∃ W, is_ejr_committee A 18 W ∧
      ∀ B : Finset (Fin 26), B.card = 18 →
        (∑ i, f (A i ∩ B).card) ≤ ∑ i, f (A i ∩ W).card) :
    8*(f 1 - f 0) ≤ 17*(f 2 - f 1) ∧ 17*(f 2 - f 1) ≤ 9*(f 1 - f 0) ∧
    17*(f 3 - f 2) ≤ 6*(f 1 - f 0) := by
  have first : f 0 ≤ f 1 := (sub_pos.mp p).le
  have lower : 8*(f 1 - f 0) ≤ 17*(f 2 - f 1) := by
    have h := trade f good 4284 2016 17 1 0 {17,18} singles
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro z hz; exact (congrArg f (show z = 0 by omega)).le) first
    norm_num at h
    linarith only [h]
  have second : f 1 ≤ f 2 := by linarith only [lower,p]
  have upper : 17*(f 2 - f 1) ≤ 9*(f 1 - f 0) := by
    have h := trade f good 2142 4046 9 0 1 {18} pairs
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        intro z hz
        interval_cases z
        · exact first
        · exact le_rfl) second
    norm_num at h
    linarith only [h]
  refine ⟨lower,upper,?_⟩
  by_cases third : f 2 ≤ f 3
  · have h := trade f good 2142 6069 6 0 2 {18} triples
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        intro z hz
        interval_cases z
        · exact first.trans second
        · exact second
        · exact le_rfl) third
    norm_num at h
    linarith only [h]
  linarith only [third,p]

end EJRParty

open Finset
namespace EJRThiele

private def seat : (Fin 18 ⊕ (Fin 4 × Fin 2)) ≃ Fin 26 :=
  (Equiv.sumCongr (Equiv.refl (Fin 18))
    (finProdFinEquiv : (Fin 4 × Fin 2) ≃ Fin 8)).trans
      (finSumFinEquiv : (Fin 18 ⊕ Fin 8) ≃ Fin 26)

private def leftIdx : (Fin 18 × Fin 17 × Fin 78) ≃ Fin 23868 :=
  (Equiv.prodCongr (Equiv.refl (Fin 18))
    (finProdFinEquiv : (Fin 17 × Fin 78) ≃ Fin 1326)).trans
      (finProdFinEquiv : (Fin 18 × Fin 1326) ≃ Fin 23868)

private def rightIdx : (Fin 4 × Fin 18 × Fin 204) ≃ Fin 14688 :=
  (Equiv.prodCongr (Equiv.refl (Fin 4))
    (finProdFinEquiv : (Fin 18 × Fin 204) ≃ Fin 3672)).trans
      (finProdFinEquiv : (Fin 4 × Fin 3672) ≃ Fin 14688)

private def voter : ((Fin 18 × Fin 17 × Fin 78) ⊕ (Fin 4 × Fin 18 × Fin 204)) ≃ Fin 38556 :=
  (Equiv.sumCongr leftIdx rightIdx).trans
    (finSumFinEquiv : (Fin 23868 ⊕ Fin 14688) ≃ Fin 38556)

private def base (i : Fin 18) := seat (.inl i)
private def extra (j : Fin 4) (x : Fin 2) := seat (.inr (j,x))
private def bases := univ.image base
private def twin (j : Fin 4) := univ.image (extra j)
private def bloc (j : Fin 4) := univ.image fun z : Fin 18 × Fin 204 => voter (.inr (j,z))

private def ballots (i : Fin 38556) : Finset (Fin 26) :=
  Sum.elim (fun z : Fin 18 × Fin 17 × Fin 78 => {base z.1, base (z.1.succAbove z.2.1)})
    (fun z : Fin 4 × Fin 18 × Fin 204 => insert (base z.2.1) (twin z.1))
    (voter.symm i)

private lemma left_ballot (i : Fin 18) (j : Fin 17) (c : Fin 78) :
    ballots (voter (.inl (i,j,c))) = {base i, base (i.succAbove j)} := by
  simp [ballots]

private lemma right_ballot (j : Fin 4) (i : Fin 18) (c : Fin 204) :
    ballots (voter (.inr (j,i,c))) = insert (base i) (twin j) := by
  simp [ballots]

private lemma base_inj : Function.Injective base := by
  intro i j h
  exact Sum.inl.inj (seat.injective h)

private lemma extra_inj (j : Fin 4) : Function.Injective (extra j) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inr.inj (seat.injective h))

private lemma base_size : bases.card = 18 := by
  rw [bases, card_image_of_injective _ base_inj, card_univ, Fintype.card_fin]

private lemma twin_size (j : Fin 4) : (twin j).card = 2 := by
  rw [twin, card_image_of_injective _ (extra_inj j), card_univ, Fintype.card_fin]

private lemma bloc_size (j : Fin 4) : (bloc j).card = 3672 := by
  have inj : Function.Injective (fun z : Fin 18 × Fin 204 => voter (.inr (j,z))) := by
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj (voter.injective h))
  rw [bloc, card_image_of_injective _ inj, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] <;> norm_num

private lemma has_base (i : Fin 18) : base i ∈ bases :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

private lemma outside (i : Fin 18) (j : Fin 4) : base i ∉ twin j := by
  intro h
  obtain ⟨x,_,he⟩ := mem_image.mp h
  have : (Sum.inr (j,x) : Fin 18 ⊕ (Fin 4 × Fin 2)) = Sum.inl i := seat.injective he
  cases this

private lemma clean (j : Fin 4) : twin j ∩ bases = ∅ := by
  apply eq_empty_of_forall_notMem
  intro c h
  obtain ⟨hc,bc⟩ := mem_inter.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp bc
  exact outside i j hc

private def countBase (B : Finset (Fin 26)) := (bases ∩ B).card
private def countExtra (B : Finset (Fin 26)) (j : Fin 4) := (twin j ∩ B).card

private lemma count_le (B : Finset (Fin 26)) (j : Fin 4) : countExtra B j ≤ 2 :=
  (card_le_card (inter_subset_left (s₁ := twin j) (s₂ := B))).trans (twin_size j).le

private lemma image_hits {α : Type} [Fintype α] (f : α → Fin 26)
    (inj : Function.Injective f) (B : Finset (Fin 26)) :
    (univ.image f ∩ B).card = ∑ i, if f i ∈ B then 1 else (0 : ℕ) := by
  rw [← filter_mem_eq_inter, card_filter, sum_image inj.injOn]

private lemma counts (B : Finset (Fin 26)) : countBase B + ∑ j, countExtra B j = B.card := by
  have h := seat.sum_comp (fun c => if c ∈ B then 1 else (0 : ℕ))
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  have r : (∑ c : Fin 26, if c ∈ B then 1 else (0 : ℕ)) = B.card := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [r] at h
  have t (j : Fin 4) : countExtra B j = ∑ i, if extra j i ∈ B then 1 else (0 : ℕ) :=
    image_hits _ (extra_inj j) B
  simp_rw [t]
  rw [countBase, bases, image_hits base base_inj]
  exact h

private lemma hits (B : Finset (Fin 26)) (j : Fin 4) (i : Fin 18) (hi : base i ∈ B) :
    (insert (base i) (twin j) ∩ B).card = countExtra B j + 1 := by
  rw [insert_inter_of_mem hi, countExtra]
  apply card_insert_of_notMem
  exact fun h => outside i j (mem_inter.mp h).1

private lemma blocked : ¬ ∃ V, bases ⊆ V ∧ is_ejr_committee ballots 21 V := by
  rintro ⟨V,hV,sz,good⟩
  have rep (j : Fin 4) : 1 ≤ countExtra V j := by
    have coh : is_ejr_cohesive_group ballots 21 2 (bloc j) := by
      constructor
      · rw [bloc_size]
      · rw [← twin_size j]
        apply card_le_card
        intro c hc
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        intro v hv
        obtain ⟨⟨i,d⟩,_,rfl⟩ := mem_image.mp hv
        rw [right_ballot]
        exact mem_insert_of_mem hc
    obtain ⟨v,hv,h⟩ := good 2 (by decide) _ coh
    obtain ⟨⟨i,d⟩,_,rfl⟩ := mem_image.mp hv
    rw [right_ballot,hits V j i (hV (has_base i))] at h
    omega
  have q : (∑ _j : Fin 4, (1 : ℕ)) ≤ ∑ j, countExtra V j :=
    sum_le_sum fun j _ => rep j
  norm_num at q
  have z := counts V
  rw [countBase, inter_eq_left.mpr hV, base_size, sz] at z
  omega

private noncomputable def miss (B : Finset (Fin 26)) (i : Fin 18) : ℝ :=
  if base i ∈ B then 0 else 1

private noncomputable def lost (B : Finset (Fin 26)) : ℝ :=
  18 - (countBase B : ℝ)

private lemma miss_sum (B : Finset (Fin 26)) : ∑ i, miss B i = lost B := by
  have hitsum : (∑ i, if base i ∈ B then (1 : ℝ) else 0) = (countBase B : ℝ) := by
    rw [countBase, bases, image_hits base base_inj]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have pt (i) : miss B i = 1 - (if base i ∈ B then (1 : ℝ) else 0) := by
    by_cases h : base i ∈ B <;> simp [miss,h]
  simp_rw [pt]
  rw [sum_sub_distrib, hitsum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,lost]
  norm_num

private noncomputable def pairTotal (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  306 * f 2 - 34 * t * (f 2 - f 1) - t * (t - 1) * ((f 1 - f 0) - (f 2 - f 1))

set_option maxHeartbeats 800000 in
private lemma pair_score (f : ℕ → ℝ) (B : Finset (Fin 26)) :
    (∑ i : Fin 18, ∑ j : Fin 17, f (({base i,base (i.succAbove j)} : Finset (Fin 26)) ∩ B).card)
      = pairTotal f (lost B) := by
  let a := f 1 - f 0
  let b := f 2 - f 1
  have one (i : Fin 18) (j : Fin 17) :
      f (({base i,base (i.succAbove j)} : Finset (Fin 26)) ∩ B).card =
        f 2 - miss B i * b - miss B (i.succAbove j) * (b + miss B i * (a-b)) := by
    have ne : base i ∉ ({base (i.succAbove j)} : Finset (Fin 26)) :=
      fun h => Fin.ne_succAbove i j (base_inj (mem_singleton.mp h))
    by_cases hi : base i ∈ B
    · rw [insert_inter_of_mem hi]
      by_cases hj : base (i.succAbove j) ∈ B
      · rw [singleton_inter_of_mem hj, card_insert_of_notMem ne, card_singleton]
        simp [miss,hi,hj]
      · rw [singleton_inter_of_notMem hj, card_insert_of_notMem (notMem_empty (base i)), card_empty]
        simp [miss,hi,hj,b] <;> ring
    · rw [insert_inter_of_notMem hi]
      by_cases hj : base (i.succAbove j) ∈ B
      · rw [singleton_inter_of_mem hj,card_singleton]
        simp [miss,hi,hj,b] <;> ring
      · rw [singleton_inter_of_notMem hj,card_empty]
        simp [miss,hi,hj,a,b] <;> ring
  have line (i : Fin 18) :
      (∑ j : Fin 17, f (({base i,base (i.succAbove j)} : Finset (Fin 26)) ∩ B).card) =
        17 * f 2 - lost B * b - miss B i * (16*b + (lost B - 1)*(a-b)) := by
    have split : ∑ j : Fin 17, miss B (i.succAbove j) = lost B - miss B i := by
      have h := Fin.sum_univ_succAbove (miss B) i
      rw [miss_sum] at h
      linarith
    simp_rw [one i]
    rw [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,split]
    by_cases h : base i ∈ B <;> simp [miss,h] <;> ring
  simp_rw [line]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,miss_sum]
  norm_num [pairTotal,a,b] <;> ring

private noncomputable def row (f : ℕ → ℝ) (t : ℝ) (x : ℕ) : ℝ :=
  (18-t)*f (x+1) + t*f x

private lemma row_score (f : ℕ → ℝ) (B : Finset (Fin 26)) (j : Fin 4) :
    (∑ i : Fin 18, f (insert (base i) (twin j) ∩ B).card) =
      row f (lost B) (countExtra B j) := by
  have point (i : Fin 18) :
      f (insert (base i) (twin j) ∩ B).card =
      f (countExtra B j + 1) + miss B i * (f (countExtra B j) - f (countExtra B j + 1)) := by
    by_cases hi : base i ∈ B
    · rw [hits B j i hi]; simp [miss,hi]
    · simp [insert_inter_of_notMem hi,miss,hi,countExtra] <;> ring
  simp_rw [point]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,miss_sum]
  norm_num [row] <;> ring

private lemma score (f : ℕ → ℝ) (B : Finset (Fin 26)) :
    (∑ v, f (ballots v ∩ B).card) =
      78 * pairTotal f (lost B) + 204 * ∑ j, row f (lost B) (countExtra B j) := by
  rw [← voter.sum_comp (fun v => f (ballots v ∩ B).card), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, left_ballot, right_ballot, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, Nat.cast_ofNat, pair_score, row_score]

private lemma score_base (f : ℕ → ℝ) :
    (∑ v, f (ballots v ∩ bases).card) = 78 * (306 * f 2) + 204 * (72 * f 1) := by
  have e (j : Fin 4) : countExtra bases j = 0 := by rw [countExtra, clean, card_empty]
  have z : lost bases = 0 := by norm_num [lost,countBase,base_size]
  rw [score]
  simp only [e, z, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [row,pairTotal] <;> ring

set_option maxHeartbeats 800000 in
private lemma row_bounds (f : ℕ → ℝ) (t : ℝ) (x : ℕ) (h0 : 0 ≤ t) (h18 : t ≤ 18)
    (hx : x ≤ 2) (decr : f 2 - f 1 ≤ f 1 - f 0) (last : f 3 - f 2 ≤ f 2 - f 1) :
    row f t x ≤ 18*f 1 - t*(f 1 - f 0) +
        (18*(f 2 - f 1) + t*((f 1 - f 0) - (f 2 - f 1)))*x ∧
    row f t x ≤ 18*f 1 - t*(f 2 - f 1) + 18*(f 2 - f 1)*x := by
  have h := mul_nonneg h0 (sub_nonneg.mpr decr)
  have l := mul_nonneg (sub_nonneg.mpr h18) (sub_nonneg.mpr last)
  constructor <;> interval_cases x <;> norm_num [row] <;> linarith only [h,l]

private lemma sum_bound (f : ℕ → ℝ) (B : Finset (Fin 26)) (size : B.card = 18) (a b : ℝ)
    (h : ∀ j, row f (lost B) (countExtra B j) ≤ a + b * (countExtra B j : ℝ)) :
    (∑ j, row f (lost B) (countExtra B j)) ≤ 4 * a + b * lost B := by
  have total := counts B
  rw [size] at total
  have tt : (countBase B : ℝ) + ∑ j, (countExtra B j : ℝ) = 18 := by
    exact_mod_cast total
  have es : ∑ j, (countExtra B j : ℝ) = lost B := by unfold lost; linarith
  calc
    _ ≤ ∑ j, (a + b * (countExtra B j : ℝ)) := sum_le_sum fun j _ => h j
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, es]
      norm_num

set_option maxHeartbeats 1800000 in
private lemma strict_max (f : ℕ → ℝ) (p : 0 < f 1 - f 0)
    (lo : 8*(f 1 - f 0) ≤ 17*(f 2 - f 1)) (hi : 17*(f 2 - f 1) ≤ 9*(f 1 - f 0))
    (q : 17*(f 3 - f 2) ≤ 6*(f 1 - f 0))
    (B : Finset (Fin 26)) (sz : B.card = 18) (ne : B ≠ bases) :
    (∑ i, f (ballots i ∩ B).card) < ∑ i, f (ballots i ∩ bases).card := by
  have smaller : countBase B < 18 := by
    by_contra! h
    unfold countBase at h
    have x : bases ∩ B = B := eq_of_subset_of_card_le inter_subset_right (sz.le.trans h)
    have y : bases ∩ B = bases :=
      eq_of_subset_of_card_le inter_subset_left (base_size.le.trans h)
    exact ne (x.symm.trans y)
  have pos : 0 < lost B :=
    sub_pos.mpr (show (countBase B : ℝ) < 18 by exact_mod_cast smaller)
  have le : lost B ≤ 18 := sub_le_self _ (Nat.cast_nonneg _)
  have d : f 2 - f 1 ≤ f 1 - f 0 := by linarith only [p,hi]
  have e : f 3 - f 2 ≤ f 2 - f 1 := by linarith only [p,lo,q]
  have lim (j : Fin 4) := row_bounds f (lost B) (countExtra B j) pos.le le (count_le B j) d e
  have margin : 204*(f 2 - f 1) < 234*((f 1 - f 0) - (f 2 - f 1)) := by
    linarith only [p,hi]
  have strict := mul_lt_mul_of_pos_left margin pos
  have weak := mul_nonneg pos.le (sub_nonneg.mpr d)
  rw [score_base,score,pairTotal]
  rcases le_total (lost B) 4 with h | h
  · have r := sum_bound f B sz _ _ (fun j => (lim j).1)
    have w := mul_nonneg (sub_nonneg.mpr h) weak
    linarith only [r,strict,w]
  · have r := sum_bound f B sz _ _ (fun j => (lim j).2)
    have w := mul_nonneg (sub_nonneg.mpr h) weak
    linarith only [r,strict,w]

theorem obstruction (f : ℕ → ℝ) (p : 0 < f 1 - f 0)
    (lo : 8*(f 1 - f 0) ≤ 17*(f 2 - f 1)) (hi : 17*(f 2 - f 1) ≤ 9*(f 1 - f 0))
    (q : 17*(f 3 - f 2) ≤ 6*(f 1 - f 0)) :
    ∃ A : Fin 38556 → Finset (Fin 26), ∀ W : Finset (Fin 26), W.card = 18 →
      (∀ B : Finset (Fin 26), B.card = 18 →
        (∑ i, f (A i ∩ B).card) ≤ ∑ i, f (A i ∩ W).card) →
      ¬ ∃ V, W ⊆ V ∧ is_ejr_committee A 21 V := by
  refine ⟨ballots,?_⟩
  intro W size maxim
  have eq : W = bases := by
    by_contra ne
    exact (strict_max f p lo hi q W size ne).not_ge (maxim bases base_size)
  rw [eq]
  exact blocked

end EJRThiele

theorem ejr_no_additive_three_steps (f : ℕ → ℝ) (gain : f 0 < f 1) :
    ∃ A : Fin 38556 → Finset (Fin 26), ¬ ∃ W, is_ejr_committee A 18 W ∧
      (∀ B : Finset (Fin 26), B.card = 18 →
        (∑ i, f (A i ∩ B).card) ≤ ∑ i, f (A i ∩ W).card) ∧
      ∃ V, W ⊆ V ∧ is_ejr_committee A 21 V := by
  by_contra h
  have win (A : Fin 38556 → Finset (Fin 26)) :
      ∃ W, is_ejr_committee A 18 W ∧
        (∀ B : Finset (Fin 26), B.card = 18 →
          (∑ i, f (A i ∩ B).card) ≤ ∑ i, f (A i ∩ W).card) ∧
        ∃ V, W ⊆ V ∧ is_ejr_committee A 21 V :=
    Classical.byContradiction (fun no => h ⟨A,no⟩)
  obtain ⟨lo,hi,q⟩ := EJRParty.force f (sub_pos.mpr gain) (by
    intro A
    obtain ⟨W,ej,best,_⟩ := win A
    exact ⟨W,ej,best⟩)
  obtain ⟨A,bad⟩ := EJRThiele.obstruction f (sub_pos.mpr gain) lo hi q
  obtain ⟨W,ej,best,ext⟩ := win A
  exact bad W ej.1 best ext
