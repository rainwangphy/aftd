import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrTwoSizesCrossingBound
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_no_uniform_joint_harmonic

Topic: social_choice   Node: 1fb14dfbf809

Provenance: original. Related work: OP-22, IN-3380. Compare the single-size harmonic rule of arXiv:1407.8269, arXiv:2007.01795 §7.1 Q2, and the fixed-winner obstructions ejr_unique_pav_no_three and ejr_unique_pav_no_two_deletions. This tests optimizing two prefixes jointly. Experiment 91663 corrects the score estimate of 91647. The two profiles require a separate analysis if combined, since seats can move between components. Experiment 91792 reduces the committee sizes. The claim concerns weights chosen independently of the approval profile.

There are two approval profiles with the same positive voter count n and candidate count m ≥ 50. Both admit a 40-member EJR committee contained in a 50-member EJR committee. For any two nonnegative real weights with positive sum, in at least one of the two profiles some nested pair of those sizes strictly beats every nested EJR pair in the weighted sum of its two harmonic approval scores. Each score sums the harmonic numbers of individual approval counts and divides by 500.
-/

namespace EJRJoint
open Finset
noncomputable section
private abbrev C := Fin 40 ⊕ ((Fin 11 × Fin 2) ⊕ (Fin 50 ⊕ (Fin 50 × Fin 50)))
private abbrev PanelA := (Fin 40 × Fin 40 × Fin 7) ⊕ (Fin 11 × Fin 40 × Fin 20)
private abbrev PanelB := (Fin 50 × Fin 150) ⊕ (Fin 50 × Fin 250)

private def base (i : Fin 40) : C := .inl i
private def arm (j : Fin 11) (b : Fin 2) : C := .inr (.inl (j,b))
private def localB (i : Fin 50) : C := .inr (.inr (.inl i))
private def link (p : Fin 50 × Fin 50) : C := .inr (.inr (.inr p))

private def roots : Finset C := univ.image base
private def wings (j : Fin 11) : Finset C := {arm j 0, arm j 1}
private def extras : Finset C := univ.image fun p : Fin 11 × Fin 2 => arm p.1 p.2
private def locals : Finset C := univ.image localB
private def links : Finset C := univ.image link
private def ball (i : Fin 50) : Finset C :=
  insert (localB i) ((univ.filter fun p : Fin 50 × Fin 50 => p.1 = i ∨ p.2 = i).image link)
private def formA : PanelA → Finset C
  | .inl (i,j,_) => {base i,base j}
  | .inr (j,i,_) => insert (base i) (wings j)
private def formB : PanelB → Finset C
  | .inl (i,_) => {localB i}
  | .inr (i,_) => ball i

private def x (W : Finset C) := (roots \ W).card
private def e (W : Finset C) := (extras ∩ W).card
private def d (W : Finset C) := (locals ∩ W).card
private def u (W : Finset C) := (links ∩ W).card
private def t (W : Finset C) := (univ.filter fun j : Fin 11 => (wings j ∩ W).Nonempty).card
private def back (W : Finset C) : ℚ :=
  3/10 * d W + 1/2 * ∑ i, harmonic (ball i ∩ W).card
private def rows (W : Finset C) : ℚ :=
  (1/25) * ∑ j, ∑ i, harmonic ((insert (base i) (wings j)) ∩ W).card
private def front (W : Finset C) : ℚ :=
  (7/500) * ∑ i, ∑ j, harmonic (({base i,base j} ∩ W : Finset C).card)
private def part (W : Finset C) : ℚ := front W + rows W

private lemma bytag {T : Type} [Fintype T] (f : T → C) (hf : Function.Injective f)
    (W : Finset C) :
    (univ.filter fun i => f i ∈ W).card = (univ.image f ∩ W).card := by
  rw [← card_image_of_injective _ hf]
  congr 1
  ext a
  simp only [mem_image,mem_filter,mem_univ,true_and,mem_inter]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,rfl⟩,h⟩
  rintro ⟨⟨i,rfl⟩,h⟩
  exact ⟨i,h,rfl⟩

private lemma rootsCount (W : Finset C) :
    (univ.filter fun i => base i ∈ W).card + x W = 40 := by
  have inj : Function.Injective base := fun _ _ => Sum.inl.inj
  rw [bytag base inj, add_comm, x, roots, card_sdiff_add_card_inter,
    card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma localsCount (W : Finset C) :
    (univ.filter fun i => localB i ∈ W).card = d W :=
  bytag localB (by intro i j e; simpa [localB] using e) W

private lemma linksCount (W : Finset C) :
    (univ.filter fun p => link p ∈ W).card = u W :=
  bytag link (by intro i j e; simpa [link] using e) W

private lemma extraPairs (W : Finset C) :
    (univ.filter fun p : Fin 11 × Fin 2 => arm p.1 p.2 ∈ W).card = e W :=
  bytag (fun p : Fin 11 × Fin 2 => arm p.1 p.2)
    (by rintro ⟨i,a⟩ ⟨j,b⟩ h; simpa [arm] using h) W

private lemma extrasCount (W : Finset C) :
    (∑ j, (wings j ∩ W).card) = e W := by
  rw [← extraPairs,← Nat.cast_id (univ.filter fun p : Fin 11 × Fin 2 => arm p.1 p.2 ∈ W).card,
    natCast_card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  have eq : wings j = univ.image (arm j) := by
    rw [show (univ : Finset (Fin 2)) = {0,1} by decide]
    simp [wings]
  have inj : Function.Injective (arm j) := by intro a b h; simpa [arm] using h
  rw [eq,← bytag _ inj, sum_boole,Nat.cast_id]

private lemma covered (W : Finset C) : t W ≤ e W := by
  rw [← extrasCount,t]
  calc
    _ = ∑ j ∈ univ.filter (fun j : Fin 11 => (wings j ∩ W).Nonempty), (1:ℕ) := by simp
    _ ≤ _ := by
      rw [sum_filter]
      apply sum_le_sum
      intro j _
      split
      · exact card_pos.mpr ‹_›
      simp

private lemma bySum {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq (I ⊕ (J ⊕ (K ⊕ L)))] (W : Finset (I ⊕ (J ⊕ (K ⊕ L)))) :
    W.card = (univ.filter fun i => Sum.inl i ∈ W).card +
      ((univ.filter fun j => Sum.inr (Sum.inl j) ∈ W).card +
        ((univ.filter fun k => Sum.inr (Sum.inr (Sum.inl k)) ∈ W).card +
          (univ.filter fun l => Sum.inr (Sum.inr (Sum.inr l)) ∈ W).card)) := by
  have size : W.card = ∑ c : I ⊕ (J ⊕ (K ⊕ L)), if c ∈ W then (1:ℕ) else 0 := by simp
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type] at size
  simpa only [sum_boole,Nat.cast_id] using size

private lemma shape (W : Finset C) : W.card + x W = 40 + e W + (d W + u W) := by
  have size : W.card = (univ.filter fun i => base i ∈ W).card +
      ((univ.filter fun p : Fin 11 × Fin 2 => arm p.1 p.2 ∈ W).card +
      ((univ.filter fun i => localB i ∈ W).card +
       (univ.filter fun p => link p ∈ W).card)) := bySum W
  rw [extraPairs,localsCount,linksCount] at size
  have h := rootsCount W
  omega

private lemma bounds (W : Finset C) :
    x W ≤ 40 ∧ e W ≤ 22 ∧ d W ≤ 50 ∧ u W ≤ 2500 ∧ t W ≤ 11 := by
  have z := rootsCount W
  rw [← extraPairs, ← localsCount, ← linksCount, t]
  refine ⟨by omega,?_,?_,?_,?_⟩ <;> apply (card_le_univ _).trans <;> simp

private lemma fVal (W : Finset C) : (∑ v, harmonic (formA v ∩ W).card)/500 = part W := by
  unfold part front rows
  simp only [PanelA,Fintype.sum_sum_type,Fintype.sum_prod_type,formA,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring

private lemma bVal (W : Finset C) : (∑ v, harmonic (formB v ∩ W).card)/500 = back W := by
  have lc : (∑ i, harmonic (({localB i} : Finset C) ∩ W).card) = (d W:ℚ) := by
    rw [← localsCount,natCast_card_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : localB i ∈ W
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h), card_singleton, if_pos h]
      norm_num [harmonic]
    rw [if_neg h,disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr h)]
    simp
  unfold back
  simp only [PanelB,Fintype.sum_sum_type,Fintype.sum_prod_type,formB,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,lc]
  ring


private def ftB (W : Finset C) (i : Fin 40) : ℚ := if base i ∈ W then 1 else 0

private lemma ftBaseSum (W : Finset C) : (∑ i, ftB W i) = 40 - (x W : ℚ) := by
  unfold ftB
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, eq_sub_iff_add_eq]
  exact_mod_cast rootsCount W

private lemma ftPair (W : Finset C) (i j : Fin 40) :
    harmonic (({base i,base j} ∩ W : Finset C).card) =
      ftB W i + ftB W j - ftB W i * ftB W j / 2 -
        (if i = j then ftB W i / 2 else 0) := by
  by_cases eq : i = j
  · subst j
    by_cases hi : base i ∈ W <;>
      norm_num [ftB,hi,harmonic,sum_range_succ]
  have dif : base i ≠ base j := by simpa [base] using eq
  by_cases hi : base i ∈ W
  · rw [insert_inter_of_mem hi]
    by_cases hj : base j ∈ W
    · rw [singleton_inter_of_mem hj, card_pair dif]
      norm_num [ftB,hi,hj,eq,harmonic,sum_range_succ]
    · rw [singleton_inter_of_notMem hj]
      norm_num [ftB,hi,hj,eq,harmonic,sum_range_succ]
  rw [insert_inter_of_notMem hi]
  by_cases hj : base j ∈ W <;>
    norm_num [ftB,hi,hj,eq,harmonic,sum_range_succ]

private lemma ftPairSum {r : ℕ} (w : Fin r → ℚ) :
    (∑ i, ∑ j, (w i + w j - w i * w j / 2 - (if i = j then w i / 2 else 0))) =
      (r:ℚ) * (∑ i, w i) + (r:ℚ) * (∑ i, w i) -
        (∑ i, w i) * (∑ i, w i) / 2 - (∑ i, w i) / 2 := by
  have row (i : Fin r) :
      (∑ j, (w i + w j - w i * w j / 2 - (if i = j then w i / 2 else 0))) =
        (r:ℚ) * w i + (∑ j, w j) - w i * (∑ j, w j) / 2 - w i / 2 := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum]
    simp [nsmul_eq_mul]
  simp_rw [row]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div, ← sum_mul, ← sum_div]

private lemma ftFront (W : Finset C) :
    front W = (7/500) * (40 * (40 - (x W:ℚ)) + 40 * (40 - (x W:ℚ)) -
      (40 - (x W:ℚ)) * (40 - (x W:ℚ)) / 2 - (40 - (x W:ℚ)) / 2) := by
  unfold front
  simp_rw [ftPair]
  rw [ftPairSum, ftBaseSum] <;> norm_num

private lemma ftSingle (W : Finset C) (j : Fin 11) (i : Fin 40) :
    harmonic ((insert (base i) (wings j)) ∩ W).card =
      harmonic (wings j ∩ W).card +
        (((wings j ∩ W).card + 1 : ℕ) : ℚ)⁻¹ * ftB W i := by
  by_cases hi : base i ∈ W
  · have miss : base i ∉ wings j ∩ W := by simp [wings,base,arm]
    rw [insert_inter_of_mem hi, card_insert_of_notMem miss, harmonic_succ]
    simp [ftB, hi]
  rw [insert_inter_of_notMem hi]
  simp [ftB, hi]

private lemma ftPrice (k : ℕ) (hk : k ≤ 2) (z : ℚ) :
    40 * harmonic k + ((k+1:ℕ):ℚ)⁻¹ * (40-z) =
      (40-z) + (20+z/2) * (if 0 < k then (1:ℚ) else 0) +
        (40/3+z/6) * ((k:ℚ) - (if 0 < k then (1:ℚ) else 0)) := by
  interval_cases k <;> norm_num [harmonic,sum_range_succ] <;> ring

private def ftTaken (W : Finset C) (j : Fin 11) : ℚ :=
  if (wings j ∩ W).Nonempty then 1 else 0

private lemma ftOneRow (W : Finset C) (j : Fin 11) :
    (∑ i, harmonic ((insert (base i) (wings j)) ∩ W).card) =
      (40-(x W:ℚ)) + (20+(x W:ℚ)/2) * ftTaken W j +
        (40/3+(x W:ℚ)/6) * (((wings j ∩ W).card:ℚ) - ftTaken W j) := by
  have k : (wings j ∩ W).card ≤ 2 :=
    (card_le_card inter_subset_left).trans (show (wings j).card ≤ 2 from card_le_two)
  simp_rw [ftSingle]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, ftBaseSum]
  simpa only [ftTaken, card_pos, Nat.cast_ofNat] using ftPrice _ k (x W:ℚ)

private lemma ftRows (W : Finset C) :
    rows W = (1/25) * (11 * (40-(x W:ℚ)) + (20+(x W:ℚ)/2) * (t W:ℚ) +
        (40/3+(x W:ℚ)/6) * ((e W:ℚ) - (t W:ℚ))) := by
  have taken : (∑ j, ftTaken W j) = (t W:ℚ) := by
    unfold ftTaken t
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold rows
  simp_rw [ftOneRow]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← mul_sum, sum_sub_distrib, taken,
    ← Nat.cast_sum, extrasCount] <;> simp only [Nat.cast_ofNat]

private lemma partFormula (W : Finset C) :
    part W = part roots - (x W:ℚ) - (7/1000)*(x W:ℚ)*((x W:ℚ)-1) +
      (4/5+(x W:ℚ)/50)*(t W:ℚ) +
      (8/15+(x W:ℚ)/150)*((e W:ℚ)-(t W:ℚ)) := by
  have empty (j : Fin 11) : wings j ∩ roots = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hw,hr⟩ := mem_inter.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    simpa [wings,base,arm] using hw
  have hx : x roots = 0 := by simp [x]
  have ht : t roots = 0 := by simp [t,empty]
  have he : e roots = 0 := by rw [← extrasCount]; simp [empty]
  unfold part
  rw [ftFront W, ftRows W, ftFront roots, ftRows roots, hx, ht, he, Nat.cast_zero]
  ring

private def vbase : Finset C :=
  roots ∪ (Finset.Iio (⟨10,by decide⟩ : Fin 11)).image (fun j => arm j 0)

private lemma rootsSub : roots ⊆ vbase := subset_union_left

private lemma vbaseCard : vbase.card = 50 := by
  let b : Fin 11 := ⟨10,by decide⟩
  have hr : roots.card = 40 := by
    have inj : Function.Injective base := fun _ _ => Sum.inl.inj
    rw [roots, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have hi : Function.Injective (fun j => arm j 0) := by
    intro i j h
    simpa [arm] using h
  have hd : Disjoint roots ((Iio b).image (fun j => arm j 0)) := by
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    simp [base,arm] at hc'
  change (roots ∪ (Iio b).image (fun j => arm j 0)).card = 50
  rw [card_union_of_disjoint hd, hr, card_image_of_injective _ hi, Fin.card_Iio] <;> rfl

private lemma vbaseCost : part vbase = part roots + 8 := by
  let b : Fin 11 := ⟨10,by decide⟩
  have hx : x vbase = 0 := by
    rw [x,sdiff_eq_empty_iff_subset.mpr rootsSub,card_empty]
  have ht : t vbase = 10 := by
    have hf : (univ.filter fun j : Fin 11 => (wings j ∩ vbase).Nonempty) = Iio b := by
      ext j
      rw [mem_filter, and_iff_right (mem_univ _)]
      constructor
      · rintro ⟨c,hc⟩
        obtain ⟨hw,hv⟩ := mem_inter.mp hc
        simp only [wings,mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl
        · simpa [b,vbase,roots,base,arm] using hv
        · simp [vbase,roots,base,arm] at hv
      · intro hj
        exact ⟨arm j 0,mem_inter.mpr ⟨by simp [wings],
          mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)⟩⟩
    rw [t,hf]
    exact Fin.card_Iio b
  have he : e vbase = 10 := by
    have sh := shape vbase
    have co := covered vbase
    rw [vbaseCard,hx] at sh
    rw [ht] at co
    omega
  rw [partFormula vbase,hx,ht,he]
  norm_num


private lemma bkDegree (a : C) :
    (univ.filter fun i => a ∈ ball i).card ≤
      (if a ∈ locals then 1 else 0) + 2 * (if a ∈ links then 1 else 0) := by
  rcases a with b | r
  · simp [ball, localB, link]
  rcases r with q | r
  · simp [ball, localB, link]
  rcases r with i | p
  · have sub : (univ.filter fun h => localB i ∈ ball h) ⊆ ({i} : Finset (Fin 50)) := by
      intro h hh
      apply mem_singleton.mpr
      symm
      simpa [ball, localB, link] using (mem_filter.mp hh).2
    have h : localB i ∈ locals := mem_image_of_mem localB (mem_univ i)
    change (univ.filter fun k => localB i ∈ ball k).card ≤
      (if localB i ∈ locals then 1 else 0) + 2 * (if localB i ∈ links then 1 else 0)
    rw [if_pos h]
    exact (card_le_card sub).trans (by rw [card_singleton]; exact Nat.le_add_right _ _)
  · have sub : (univ.filter fun i => link p ∈ ball i) ⊆ ({p.1, p.2} : Finset (Fin 50)) := by
      intro i hi
      have hm := (mem_filter.mp hi).2
      rw [ball, mem_insert] at hm
      rcases hm with he | hm
      · simp [link, localB] at he
      obtain ⟨q,hq,he⟩ := mem_image.mp hm
      have eq : q = p := by simpa [link] using he
      subst q
      rw [mem_insert, mem_singleton]
      exact ((mem_filter.mp hq).2).imp Eq.symm Eq.symm
    have h : link p ∈ links := mem_image_of_mem link (mem_univ p)
    change (univ.filter fun i => link p ∈ ball i).card ≤
      (if link p ∈ locals then 1 else 0) + 2 * (if link p ∈ links then 1 else 0)
    rw [if_pos h, mul_one]
    exact (card_le_card sub).trans (card_le_two.trans (Nat.le_add_left _ _))

private lemma bkCount (W : Finset C) :
    (∑ i, (ball i ∩ W).card) ≤ d W + 2 * u W := by
  have eq (S : Finset C) : (S ∩ W).card = ∑ a ∈ W, if a ∈ S then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, inter_comm]
  simp only [d, u, eq]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← card_filter]
  exact bkDegree a

private lemma backCoverage (W : Finset C) :
    (univ.filter fun i => (ball i ∩ W).Nonempty).card ≤ d W + 2*u W := by
  apply le_trans _ (bkCount W)
  rw [card_filter]
  refine sum_le_sum fun i _ => ?_
  split
  · exact card_pos.mpr ‹_›
  · exact Nat.zero_le _

private lemma bkStep (k : ℕ) : harmonic (k+1) ≤ harmonic k + 1 := by
  have h : (1 : ℚ) ≤ ((k+1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
  rw [harmonic_succ]
  exact add_le_add le_rfl (inv_le_one_of_one_le₀ h)

private lemma bkHarm1 (k : ℕ) : harmonic k ≤ (k : ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (bkStep k).trans (add_le_add ih le_rfl)

private lemma bkHarm2 (k : ℕ) : 2 * harmonic k ≤ (k : ℚ) + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      norm_num [harmonic, sum_range_succ]
    have h2 : (2 : ℚ) ≤ ((k+1 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ k+1 by omega)
    have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 2) h2
    rw [harmonic_succ]
    push_cast at hi ⊢
    linarith only [hi, ih]

private lemma bkBound (W : Finset C) :
    (∑ i, ((ball i ∩ W).card : ℚ)) ≤ (d W : ℚ) + 2 * u W := by
  exact_mod_cast bkCount W

private lemma back1 (W : Finset C) : back W ≤ 4/5 * (d W:ℚ) + u W := by
  have h : (∑ i, harmonic (ball i ∩ W).card) ≤ ∑ i, ((ball i ∩ W).card : ℚ) :=
    sum_le_sum fun i _ => bkHarm1 _
  unfold back
  linarith only [h, bkBound W]

private lemma back2 (W : Finset C) :
    back W ≤ 25/2 + 11/20 * (d W:ℚ) + 1/2 * u W := by
  have h : (∑ i, 2 * harmonic (ball i ∩ W).card) ≤ ∑ i, (((ball i ∩ W).card : ℚ) + 1) :=
    sum_le_sum fun i _ => bkHarm2 _
  rw [← mul_sum, sum_add_distrib, show (∑ _ : Fin 50, (1 : ℚ)) = 50 by simp] at h
  unfold back
  linarith only [h, bkBound W]

private def few : Finset C :=
  (Iio (⟨40, by decide⟩ : Fin 50)).image localB

private lemma bkInj : Function.Injective localB := by
  intro i j h
  simpa [localB] using h

private lemma fewCard : few.card = 40 := by
  rw [few, card_image_of_injective _ bkInj]
  exact Fin.card_Iio _

private lemma localsCard : locals.card = 50 := by
  rw [locals, card_image_of_injective _ bkInj, card_univ, Fintype.card_fin]

private lemma fewSub : few ⊆ locals := by
  unfold few locals
  exact image_mono localB (subset_univ _)

private lemma bkCost (S : Finset (Fin 50)) :
    back (S.image localB) = 4/5 * (S.card : ℚ) := by
  have sub : S.image localB ⊆ locals := image_mono localB (subset_univ S)
  have hd : d (S.image localB) = S.card := by
    rw [d, inter_eq_right.mpr sub, card_image_of_injective _ bkInj]
  have he (i : Fin 50) : harmonic (ball i ∩ S.image localB).card =
      if i ∈ S then (1 : ℚ) else 0 := by
    have eq : ball i ∩ S.image localB = ({localB i} : Finset C) ∩ S.image localB := by
      ext a
      by_cases h : a ∈ S.image localB
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        simp [ball, localB, link]
      · simp [h]
    have hm : localB i ∈ S.image localB ↔ i ∈ S := by simp [localB]
    rw [eq]
    by_cases h : i ∈ S
    · rw [singleton_inter_of_mem (hm.mpr h), card_singleton, if_pos h]
      norm_num [harmonic, sum_range_succ]
    · rw [singleton_inter_of_notMem (mt hm.mp h), if_neg h]
      simp
  unfold back
  rw [hd]
  simp_rw [he]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]
  ring

private lemma localsCost : back locals = 40 := by
  rw [locals, bkCost, card_univ, Fintype.card_fin]
  norm_num

private lemma fewCost : back few = 32 := by
  rw [few, bkCost, Fin.card_Iio]
  norm_num


private lemma gsRepresent {n m k ℓ : ℕ} {X : Type}
    {Panel : Type} {form : Panel → Finset C}
    (f : Panel ≃ Fin n) (g : C ≃ Fin m) (A : Fin n → Finset (Fin m))
    (ap : ∀ v, A (f v) = (form v).image g) (W : Finset C)
    (rep : ∀ G, is_ejr_cohesive_group A k ℓ G → ∃ i ∈ G, ℓ ≤ (A i ∩ (W.image g)).card)
    (H : Finset X) (p : X → Panel) (inj : Function.Injective p)
    (sz : ℓ * n ≤ H.card * k) (D : Finset C) (dc : D.card = ℓ)
    (common : ∀ z ∈ H, D ⊆ form (p z)) :
    ∃ z ∈ H, ℓ ≤ (form (p z) ∩ W).card := by
  let P := fun z => f (p z)
  have pinj : Function.Injective P := f.injective.comp inj
  have co : is_ejr_cohesive_group A k ℓ (H.image P) := by
    refine ⟨by rw [card_image_of_injective _ pinj]; exact sz, ?_⟩
    have sub : D.image g ⊆ univ.filter fun c => ∀ i ∈ H.image P, c ∈ A i := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      change g a ∈ A (f (p z))
      rw [ap]
      exact mem_image_of_mem g (common z hz ha)
    simpa only [card_image_of_injective _ g.injective,dc] using card_le_card sub
  obtain ⟨i,hi,good⟩ := rep _ co
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  change ℓ ≤ (A (f (p z)) ∩ W.image g).card at good
  rw [ap, ← image_inter _ _ g.injective, card_image_of_injective _ g.injective] at good
  exact ⟨z,hz,good⟩

private lemma groupEarly {n m : ℕ} (f : PanelB ≃ Fin n) (g : C ≃ Fin m)
    (hn : n = 20000) (A : Fin n → Finset (Fin m))
    (ap : ∀ v, A (f v) = (formB v).image g) (W : Finset C)
    (jr : ∀ G, is_ejr_cohesive_group A 40 1 G → ∃ i ∈ G, 1 ≤ (A i ∩ (W.image g)).card) :
    49 ≤ d W + 2*u W := by
  let M := univ.filter fun i => (ball i ∩ W).Nonempty
  refine le_trans (show 49 ≤ M.card from ?_) (backCoverage W)
  by_contra! small
  have two : 1 < (Mᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp two
  let H := ({i,j} : Finset (Fin 50)) ×ˢ (univ : Finset (Fin 250))
  let p : Fin 50 × Fin 250 → PanelB := fun z => .inr (z.1,z.2)
  have inj : Function.Injective p := by
    intro a b h
    simpa only [p,Sum.inr.injEq] using h
  have sz : 1 * n ≤ H.card * 40 := by
    unfold H
    rw [hn,card_product,card_pair ne,card_univ,Fintype.card_fin]
  have share (z) (hz : z ∈ H) : {link (i,j)} ⊆ formB (p z) := by
    have side : z.1 = i ∨ z.1 = j := by
      simpa only [mem_insert,mem_singleton] using (mem_product.mp hz).1
    change {link (i,j)} ⊆ ball z.1
    unfold ball
    apply singleton_subset_iff.mpr
    apply mem_insert_of_mem
    exact mem_image_of_mem link (mem_filter.mpr ⟨mem_univ _,side.imp Eq.symm Eq.symm⟩)
  obtain ⟨z,hz,good⟩ := gsRepresent (form := formB) f g A ap W jr H p inj sz {link (i,j)}
    (card_singleton _) share
  have hit : z.1 ∈ M := mem_filter.mpr ⟨mem_univ _,card_pos.mp good⟩
  have side : z.1 = i ∨ z.1 = j := by
    simpa only [mem_insert,mem_singleton] using (mem_product.mp hz).1
  rcases side with h | h
  · exact (mem_compl.mp hi) (h ▸ hit)
  · exact (mem_compl.mp hj) (h ▸ hit)

private lemma groupLate {n m : ℕ} (f : PanelA ≃ Fin n) (g : C ≃ Fin m)
    (hn : n = 20000) (A : Fin n → Finset (Fin m))
    (ap : ∀ v, A (f v) = (formA v).image g) (W : Finset C)
    (late : ∀ G, is_ejr_cohesive_group A 50 2 G → ∃ i ∈ G, 2 ≤ (A i ∩ (W.image g)).card) :
    t W = 11 := by
  have row (j : Fin 11) : (wings j ∩ W).Nonempty := by
    let H := (univ : Finset (Fin 40 × Fin 20))
    let p : Fin 40 × Fin 20 → PanelA := fun z => .inr (j,z.1,z.2)
    have inj : Function.Injective p := by
      intro a b h
      simp only [p,Sum.inr.injEq] at h
      exact (Prod.mk.inj h).2
    have sz : 2 * n ≤ H.card * 50 := by
      unfold H
      rw [hn,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have dc : (wings j).card = 2 := by
      unfold wings
      exact card_pair (by simp [arm])
    have share (z) (_ : z ∈ H) : wings j ⊆ formA (p z) := by
      change wings j ⊆ insert (base z.1) (wings j)
      exact subset_insert _ _
    obtain ⟨z,_,good⟩ := gsRepresent (form := formA) f g A ap W late H p inj sz (wings j) dc share
    by_contra miss
    have sub : formA (p z) ∩ W ⊆ {base z.1} := by
      intro a ha
      obtain ⟨ha,hw⟩ := mem_inter.mp ha
      change a ∈ insert (base z.1) (wings j) at ha
      rcases mem_insert.mp ha with eq | hwg
      · exact mem_singleton.mpr eq
      · exact False.elim (miss ⟨a,mem_inter.mpr ⟨hwg,hw⟩⟩)
    have bad := good.trans (card_le_card sub)
    rw [card_singleton] at bad
    omega
  have allRows : (univ.filter fun j => (wings j ∩ W).Nonempty) = univ :=
    filter_eq_self.mpr (fun j _ => row j)
  unfold t
  rw [allRows,card_univ,Fintype.card_fin]


private def J (a : ℚ) := a/50 - 7/1000*a*(a-1)

private lemma jmax (a : ℚ) : J a ≤ 3/100 := by
  unfold J
  nlinarith only [sq_nonneg (14*a - 27)]

private lemma tops (W : Finset C) :
    part W ≤ part roots + 4/5*((W.card:ℚ)-40) + J (x W) ∧
    part W ≤ part roots + 4/5*((W.card:ℚ)-40) - (x W:ℚ)/5 + (x W:ℚ)*e W/50 := by
  have hx : (x W:ℚ) ≤ 40 := by exact_mod_cast (bounds W).1
  have xn : (0:ℚ) ≤ x W := by positivity
  have en : (t W:ℚ) ≤ e W := by exact_mod_cast covered W
  have tt : (t W:ℚ) ≤ 11 := by exact_mod_cast (bounds W).2.2.2.2
  have sl : 40+(e W:ℚ) ≤ (W.card:ℚ)+x W := by
    exact_mod_cast (show 40+e W ≤ W.card+x W by have := shape W; omega)
  have q : (0:ℚ) ≤ (x W:ℚ)*(x W-1:ℚ) := by
    by_cases h : x W = 0
    · simp [h]
    have : (1:ℚ) ≤ x W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact mul_nonneg xn (sub_nonneg.mpr this)
  rw [partFormula]
  unfold J
  have pp := mul_le_mul_of_nonneg_left tt xn
  have ee := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr en)
  have le := mul_le_mul_of_nonneg_left en xn
  exact ⟨by linarith only [sl,pp,ee], by linarith only [sl,q,le,ee]⟩

private lemma costA (U V : Finset C) (hu : U.card = 40) (hv : V.card = 50)
    (sub : U ⊆ V) (hit : t V = 11) :
    part U ≤ part roots - 17/100 ∧ part V ≤ part vbase + 3/100 := by
  have sv := shape V
  have su := shape U
  have cv := covered V
  have xx : x V ≤ x U := card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)
  have low : (1:ℚ) ≤ x U := by exact_mod_cast (show 1 ≤ x U by omega)
  constructor
  · by_cases h : (x U:ℚ) ≤ 8
    · have eu : (e U:ℚ) ≤ x U := by exact_mod_cast (show e U ≤ x U by omega)
      have p := (tops U).2
      rw [hu] at p
      push_cast at p
      have em := mul_le_mul_of_nonneg_left eu (Nat.cast_nonneg (α:=ℚ) (x U))
      linarith only [p,em,low,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h)]
    have p := (tops U).1
    rw [hu] at p
    push_cast at p
    unfold J at p
    linarith only [p,not_le.mp h,sq_nonneg ((x U:ℚ)-8)]
  rw [vbaseCost]
  have p := (tops V).1
  rw [hv] at p
  push_cast at p
  linarith only [p,jmax (x V)]

private lemma bslots (W : Finset C) : d W + u W ≤ W.card := by
  have hx := (bounds W).1
  have hs := shape W
  omega

private lemma costB (U V : Finset C) (hu : U.card = 40) (hv : V.card = 50)
    (sub : U ⊆ V) (hit : 49 ≤ d U + 2*u U) :
    0 < u U ∧ back U ≤ back few + (u U:ℚ)/5 ∧ back V ≤ back locals - (u U:ℚ)/20 := by
  have su := bslots U
  have sv := bslots V
  have du : (d U:ℚ)+u U ≤ 40 := by exact_mod_cast (show d U + u U ≤ 40 by omega)
  have dv : (d V:ℚ)+u V ≤ 50 := by exact_mod_cast (show d V + u V ≤ 50 by omega)
  have uu : (u U:ℚ) ≤ u V := by
    exact_mod_cast (show u U ≤ u V from card_le_card (inter_subset_inter (Subset.refl _) sub))
  rw [fewCost,localsCost]
  exact ⟨by omega,by linarith only [du,back1 U],by linarith only [dv,uu,back2 V]⟩

private lemma lowA (c : C) : part {c} < 2 := by
  have z : part (∅ : Finset C) = 0 := by simp [part,front,rows]
  have zx : x (∅ : Finset C) = 40 := by simpa [base] using rootsCount ∅
  have zr := partFormula ∅
  rw [zx, z] at zr
  norm_num [e,t] at zr
  have s := shape {c}
  rw [card_singleton] at s
  have r := (bounds {c}).1
  have h := covered {c}
  have cases : (x {c} = 39 ∧ e {c} = 0 ∧ t {c} = 0) ∨
      (x {c} = 40 ∧ e {c} = 0 ∧ t {c} = 0) ∨
      (x {c} = 40 ∧ e {c} = 1 ∧ t {c} = 0) ∨
      (x {c} = 40 ∧ e {c} = 1 ∧ t {c} = 1) := by omega
  rw [partFormula]
  rcases cases with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩ <;>
    rw [a,b,d] <;> push_cast <;> linarith only [zr]

private lemma lowB (c : C) : back {c} < 2 := by
  have s := bslots {c}
  rw [card_singleton] at s
  have p : (d {c}:ℚ)+u {c} ≤ 1 := by exact_mod_cast s
  linarith only [back1 {c},p,Nat.cast_nonneg (α:=ℚ) (d {c})]


variable {n m : ℕ} {Panel : Type} [Fintype Panel]

private def points (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) : ℚ :=
  (∑ i, harmonic (A i ∩ W).card)/500

private lemma pull (f : Panel ≃ Fin n) (g : C ≃ Fin m) (F : Panel → Finset C)
    (A : Fin n → Finset (Fin m)) (ap : ∀ v, A (f v) = (F v).image g)
    (p : Finset C → ℚ) (val : ∀ W, (∑ v, harmonic (F v ∩ W).card)/500 = p W)
    (W : Finset C) : points A (W.image g) = p W := by
  unfold points
  rw [← val W, ← Equiv.sum_comp f]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [ap, ← image_inter _ _ g.injective,card_image_of_injective _ g.injective]

private lemma feasible (g : C ≃ Fin m) (hn : n = 20000) (hm : 50 ≤ m)
    (A : Fin n → Finset (Fin m)) (low : ∀ c, points A (({c} : Finset C).image g) < 2) :
    ∃ U V, is_ejr_committee A 40 U ∧ U ⊆ V ∧ is_ejr_committee A 50 V := by
  obtain ⟨U,V,size,sub,good,rep⟩ :=
    ejr_two_sizes_crossing_bound A (by omega) (a:=40) (by omega) hm
  refine ⟨U,V,⟨size,?_⟩,sub,good⟩
  intro r hr G hG
  by_cases r1 : r = 1
  · exact rep r hr G hG (.inl r1)
  obtain ⟨a,ha⟩ := card_pos.mp (hr.trans hG.2)
  obtain ⟨c,rfl⟩ := g.surjective a
  have tot : (G.card : ℚ) ≤ ∑ i, harmonic (A i ∩ {g c}).card := by
    calc
      _ = ∑ i ∈ G, (1 : ℚ) := by simp
      _ = ∑ i ∈ G, harmonic (A i ∩ {g c}).card := by
        apply sum_congr rfl
        intro i hi
        rw [inter_eq_right.mpr (singleton_subset_iff.mpr ((mem_filter.mp ha).2 i hi))]
        norm_num [harmonic]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        exact Finset.sum_nonneg (fun _ _ => by positivity)
  have bad := low c
  rw [image_singleton,points] at bad
  have sz := hG.1
  have nt : r * 20000 ≤ G.card * 40 := by rw [← hn]; exact sz
  have high : (1000:ℚ) ≤ G.card := by exact_mod_cast (show 1000 ≤ G.card by omega)
  exfalso
  linarith only [tot,high,bad]

private def loses (A : Fin n → Finset (Fin m)) (a b : ℝ) : Prop :=
  ∃ S T : Finset (Fin m), S.card = 40 ∧ S ⊆ T ∧ T.card = 50 ∧
    ∀ U V, is_ejr_committee A 40 U → U ⊆ V → is_ejr_committee A 50 V →
      a * points A U + b * points A V < a * points A S + b * points A T

private lemma liftLoss (g : C ≃ Fin m) (A : Fin n → Finset (Fin m)) (a b : ℝ)
    (p : Finset C → ℚ) (cost : ∀ W, points A (W.image g) = p W)
    (S T : Finset C) (hs : S.card = 40) (hst : S ⊆ T) (ht : T.card = 50)
    (bad : ∀ U V : Finset C, U.card = 40 → U ⊆ V → V.card = 50 →
      is_ejr_committee A 40 (U.image g) → is_ejr_committee A 50 (V.image g) →
        a * p U + b * p V < a * p S + b * p T) :
    loses A a b := by
  refine ⟨S.image g,T.image g,by rw [card_image_of_injective _ g.injective,hs],
    image_subset_image hst,by rw [card_image_of_injective _ g.injective,ht],?_⟩
  intro X Y hx hxy hy
  let U := X.image g.symm
  let V := Y.image g.symm
  have ux : U.image g = X := by simp [U,image_image]
  have vy : V.image g = Y := by simp [V,image_image]
  have us : U.card = 40 := (card_image_of_injective _ g.symm.injective).trans hx.1
  have vs : V.card = 50 := (card_image_of_injective _ g.symm.injective).trans hy.1
  rw [← ux, ← vy,cost,cost,cost,cost]
  exact bad U V us (image_subset_image hxy) vs (ux.symm ▸ hx) (vy.symm ▸ hy)

private lemma failsA (f : PanelA ≃ Fin n) (g : C ≃ Fin m) (hn : n = 20000)
    (A : Fin n → Finset (Fin m)) (ap : ∀ v, A (f v) = (formA v).image g)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (pos : 0 < a+b) (h : b ≤ 5*a) :
    loses A a b := by
  have r : roots.card = 40 := by
    rw [roots,card_image_of_injective _ (show Function.Injective base from fun _ _ => Sum.inl.inj),
        card_univ,Fintype.card_fin]
  apply liftLoss g A a b part (pull f g formA A ap part fVal) roots vbase r rootsSub vbaseCard
  intro U V hu hs hv _ late
  obtain ⟨p,q⟩ := costA U V hu hv hs (groupLate f g hn A ap V (late.2 2 (by decide)))
  have p' : (part U:ℝ) ≤ part roots - 17/100 := by
    have hq := (Rat.cast_le (K:=ℝ)).2 p
    push_cast at hq
    exact hq
  have q' : (part V:ℝ) ≤ part vbase + 3/100 := by
    have hq := (Rat.cast_le (K:=ℝ)).2 q
    push_cast at hq
    exact hq
  linarith only [mul_le_mul_of_nonneg_left p' ha,mul_le_mul_of_nonneg_left q' hb,pos,h]

private lemma failsB (f : PanelB ≃ Fin n) (g : C ≃ Fin m) (hn : n = 20000)
    (A : Fin n → Finset (Fin m)) (ap : ∀ v, A (f v) = (formB v).image g)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 5*a < b) :
    loses A a b := by
  apply liftLoss g A a b back (pull f g formB A ap back bVal) few locals fewCard fewSub localsCard
  intro U V hu hs hv early _
  obtain ⟨u0,p,q⟩ := costB U V hu hv hs (groupEarly f g hn A ap U (early.2 1 le_rfl))
  have p' : (back U:ℝ) ≤ back few + (u U:ℝ)/5 := by
    have hq := (Rat.cast_le (K:=ℝ)).2 p
    push_cast at hq
    exact hq
  have q' : (back V:ℝ) ≤ back locals - (u U:ℝ)/20 := by
    have hq := (Rat.cast_le (K:=ℝ)).2 q
    push_cast at hq
    exact hq
  have hh : 4*a < b := by linarith
  have up : (0:ℝ) < u U := by exact_mod_cast u0
  linarith only [mul_le_mul_of_nonneg_left p' ha,mul_le_mul_of_nonneg_left q' hb,
    mul_lt_mul_of_pos_right hh up]

end
end EJRJoint

open EJRJoint

theorem ejr_no_uniform_joint_harmonic :
    ∃ n m : ℕ, 0 < n ∧ 50 ≤ m ∧ ∃ P : Bool → Fin n → Finset (Fin m),
      (∀ i, ∃ U V, is_ejr_committee (P i) 40 U ∧ U ⊆ V ∧ is_ejr_committee (P i) 50 V) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
        ∃ i, ∃ S T : Finset (Fin m), S.card = 40 ∧ S ⊆ T ∧ T.card = 50 ∧
          ∀ U V, is_ejr_committee (P i) 40 U → U ⊆ V → is_ejr_committee (P i) 50 V →
            let H : Finset (Fin m) → ℚ := fun W => (∑ j, harmonic (P i j ∩ W).card)/500
            a * H U + b * H V < a * H S + b * H T := by
  have sa : Fintype.card PanelA = 20000 := by norm_num [PanelA]
  have sb : Fintype.card PanelB = 20000 := by norm_num [PanelB]
  have sm : 50 ≤ Fintype.card C := by norm_num [C]
  obtain ⟨n,hn,⟨f⟩,⟨k⟩⟩ : ∃ n : ℕ, n = 20000 ∧ Nonempty (PanelA ≃ Fin n) ∧
      Nonempty (PanelB ≃ Fin n) :=
    ⟨20000,rfl,⟨Fintype.equivFinOfCardEq sa⟩,⟨Fintype.equivFinOfCardEq sb⟩⟩
  obtain ⟨m,hm,⟨g⟩⟩ : ∃ m : ℕ, 50 ≤ m ∧ Nonempty (C ≃ Fin m) :=
    ⟨_,sm,⟨Fintype.equivFin C⟩⟩
  let A := fun j => (formA (f.symm j)).image g
  let B := fun j => (formB (k.symm j)).image g
  have ap : ∀ v, A (f v) = (formA v).image g := by intro v; simp only [A,f.symm_apply_apply]
  have bp : ∀ v, B (k v) = (formB v).image g := by intro v; simp only [B,k.symm_apply_apply]
  let P : Bool → Fin n → Finset (Fin m) := fun i => if i then A else B
  refine ⟨n,m,by omega,hm,P,?_,?_⟩
  · intro i
    cases i
    · apply feasible g hn hm B
      intro c
      rw [pull k g formB B bp back bVal]
      exact lowB c
    apply feasible g hn hm A
    intro c
    rw [pull f g formA A ap part fVal]
    exact lowA c
  intro a b ha hb pos
  rcases le_or_gt b (5*a) with h|h
  · exact ⟨true,failsA f g hn A ap a b ha hb pos h⟩
  exact ⟨false,failsB k g hn B bp a b ha hb h⟩
