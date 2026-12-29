import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrTwoSizesCrossingBound
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_nested_harmonic_domination

Topic: social_choice   Node: d0793e459232

Provenance: original. Related work: IN-3380, OP-22, experiment 92385. Compare the harmonic rule of arXiv:1407.8269, arXiv:2007.01795 §7.1 Q2, and arXiv:2612.35194 on a Pareto condition for individual voters. The two objectives here are aggregate harmonic scores. Strengthens the two-profile obstruction ejr_no_uniform_joint_harmonic to domination within one profile. The estimate from 91647 was invalid for the disjoint union. Here the same row voters who support a link can also gain from extra row seats.

There is a single approval profile with a positive number of voters and at least 200 candidates that admits a 160-member EJR committee inside a 200-member EJR committee. For every such pair there is another nested pair of the same sizes whose harmonic approval scores at the two sizes are both at least as high, with strict improvement at one or both sizes. A score is the sum of harmonic numbers of the voters’ approval counts, divided by 16000.
-/

namespace EJRSolo
open Finset
noncomputable section
private abbrev C := Fin 160 ⊕ ((Fin 43 × Fin 2) ⊕ Finset (Fin 160))
private abbrev Panel := (Fin 160 × Fin 160 × Fin 57) ⊕ (Fin 43 × Fin 160 × Fin 160)
private def base (i : Fin 160) : C := .inl i
private def arm (j : Fin 43) (b : Fin 2) : C := .inr (.inl (j,b))
private def link (p : Finset (Fin 160)) : C := .inr (.inr p)
private def roots : Finset C := univ.image base
private def wings (j : Fin 43) : Finset C := {arm j 0, arm j 1}
private def extras : Finset C := univ.image fun p : Fin 43 × Fin 2 => arm p.1 p.2
private def links : Finset C := univ.image link
private def touch (i : Fin 160) : Finset C :=
  (univ.filter fun p : Finset (Fin 160) => p.card = 3 ∧ i ∈ p).image link
private def row (j : Fin 43) (i : Fin 160) := insert (base i) (wings j) ∪ touch i
private def form : Panel → Finset C
  | .inl (i,j,_) => {base i,base j}
  | .inr (j,i,_) => row j i
private def x (W : Finset C) := (roots \ W).card
private def e (W : Finset C) := (extras ∩ W).card
private def u (W : Finset C) := (links ∩ W).card
private def t (W : Finset C) := (univ.filter fun j : Fin 43 => (wings j ∩ W).Nonempty).card
private def gross (W : Finset C) : ℚ :=
  (1/100) * ∑ j, ∑ i, harmonic (row j i ∩ W).card
private def rows (W : Finset C) : ℚ :=
  (1/100) * ∑ j, ∑ i, harmonic ((insert (base i) (wings j)) ∩ W).card
private def front (W : Finset C) : ℚ :=
  (57/16000) * ∑ i, ∑ j, harmonic (({base i,base j} ∩ W : Finset C).card)
private def part (W : Finset C) : ℚ := front W + rows W

private def pay (W : Finset C) : ℚ := front W + gross W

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
    (univ.filter fun i => base i ∈ W).card + x W = 160 := by
  have inj : Function.Injective base := fun _ _ => Sum.inl.inj
  rw [bytag base inj, add_comm, x, roots, card_sdiff_add_card_inter,
    card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma linksCount (W : Finset C) :
    (univ.filter fun p => link p ∈ W).card = u W :=
  bytag link (by intro i j e; simpa [link] using e) W

private lemma extraPairs (W : Finset C) :
    (univ.filter fun p : Fin 43 × Fin 2 => arm p.1 p.2 ∈ W).card = e W :=
  bytag (fun p : Fin 43 × Fin 2 => arm p.1 p.2)
    (by rintro ⟨i,a⟩ ⟨j,b⟩ h; simpa [arm] using h) W

private lemma extrasCount (W : Finset C) :
    (∑ j, (wings j ∩ W).card) = e W := by
  rw [← extraPairs,← Nat.cast_id (univ.filter fun p : Fin 43 × Fin 2 => arm p.1 p.2 ∈ W).card,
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
    _ = ∑ j ∈ univ.filter (fun j : Fin 43 => (wings j ∩ W).Nonempty), (1:ℕ) := by simp
    _ ≤ _ := by
      rw [sum_filter]
      apply sum_le_sum
      intro j _
      split
      · exact card_pos.mpr ‹_›
      simp

private lemma bySum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq (I ⊕ (J ⊕ K))] (W : Finset (I ⊕ (J ⊕ K))) :
    W.card = (univ.filter fun i => Sum.inl i ∈ W).card +
      ((univ.filter fun j => Sum.inr (Sum.inl j) ∈ W).card +
        (univ.filter fun k => Sum.inr (Sum.inr k) ∈ W).card) := by
  have size : W.card = ∑ c : I ⊕ (J ⊕ K), if c ∈ W then (1:ℕ) else 0 := by simp
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at size
  simpa only [sum_boole,Nat.cast_id] using size

private lemma shape (W : Finset C) : W.card + x W = 160 + e W + u W := by
  have size : W.card = (univ.filter fun i => base i ∈ W).card +
      ((univ.filter fun p : Fin 43 × Fin 2 => arm p.1 p.2 ∈ W).card +
       (univ.filter fun p => link p ∈ W).card) := bySum W
  rw [extraPairs,linksCount] at size
  have h := rootsCount W
  omega

private lemma bounds (W : Finset C) : x W ≤ 160 ∧ e W ≤ 86 ∧ t W ≤ 43 := by
  have z := rootsCount W
  rw [← extraPairs,t]
  refine ⟨by omega,?_,?_⟩ <;> apply (card_le_univ _).trans <;> simp

private lemma fVal (W : Finset C) : (∑ v, harmonic (form v ∩ W).card)/16000 = pay W := by
  unfold pay front gross
  simp only [Panel,Fintype.sum_sum_type,Fintype.sum_prod_type,form,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring


private def ftB (W : Finset C) (i : Fin 160) : ℚ := if base i ∈ W then 1 else 0

private lemma ftBaseSum (W : Finset C) : (∑ i, ftB W i) = 160 - (x W : ℚ) := by
  unfold ftB
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, eq_sub_iff_add_eq]
  exact_mod_cast rootsCount W

private lemma ftPair (W : Finset C) (i j : Fin 160) :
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
    front W = (57/16000) * (160 * (160 - (x W:ℚ)) + 160 * (160 - (x W:ℚ)) -
      (160 - (x W:ℚ)) * (160 - (x W:ℚ)) / 2 - (160 - (x W:ℚ)) / 2) := by
  unfold front
  simp_rw [ftPair]
  rw [ftPairSum, ftBaseSum] <;> norm_num

private lemma ftSingle (W : Finset C) (j : Fin 43) (i : Fin 160) :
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
    160 * harmonic k + ((k+1:ℕ):ℚ)⁻¹ * (160-z) =
      (160-z) + (80+z/2) * (if 0 < k then (1:ℚ) else 0) +
        (160/3+z/6) * ((k:ℚ) - (if 0 < k then (1:ℚ) else 0)) := by
  interval_cases k <;> norm_num [harmonic,sum_range_succ] <;> ring

private def ftTaken (W : Finset C) (j : Fin 43) : ℚ :=
  if (wings j ∩ W).Nonempty then 1 else 0

private lemma ftOneRow (W : Finset C) (j : Fin 43) :
    (∑ i, harmonic ((insert (base i) (wings j)) ∩ W).card) =
      (160-(x W:ℚ)) + (80+(x W:ℚ)/2) * ftTaken W j +
        (160/3+(x W:ℚ)/6) * (((wings j ∩ W).card:ℚ) - ftTaken W j) := by
  have k : (wings j ∩ W).card ≤ 2 :=
    (card_le_card inter_subset_left).trans (show (wings j).card ≤ 2 from card_le_two)
  simp_rw [ftSingle]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, ftBaseSum]
  simpa only [ftTaken, card_pos, Nat.cast_ofNat] using ftPrice _ k (x W:ℚ)

private lemma ftRows (W : Finset C) :
    rows W = (1/100) * (43 * (160-(x W:ℚ)) + (80+(x W:ℚ)/2) * (t W:ℚ) +
        (160/3+(x W:ℚ)/6) * ((e W:ℚ) - (t W:ℚ))) := by
  have taken : (∑ j, ftTaken W j) = (t W:ℚ) := by
    unfold ftTaken t
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold rows
  simp_rw [ftOneRow]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← mul_sum, sum_sub_distrib, taken,
    ← Nat.cast_sum, extrasCount] <;> simp only [Nat.cast_ofNat]

private lemma partFormula (W : Finset C) :
    part W = part roots - (x W:ℚ) - (57/32000)*(x W:ℚ)*((x W:ℚ)-1) +
      (4/5+(x W:ℚ)/200)*(t W:ℚ) +
      (8/15+(x W:ℚ)/600)*((e W:ℚ)-(t W:ℚ)) := by
  have empty (j : Fin 43) : wings j ∩ roots = ∅ := by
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


private def exBuild (R : Finset (Fin 160)) (T : Finset (Fin 43)) : Finset C :=
  R.image base ∪ T.image (fun j => arm j 0)

private lemma exCounts (R : Finset (Fin 160)) (T : Finset (Fin 43))
    (r s : ℕ) (hr : R.card = r) (hs : T.card = s) :
    (exBuild R T).card = r+s ∧ x (exBuild R T) = 160-r ∧
    t (exBuild R T) = s ∧ u (exBuild R T) = 0 := by
  have bi : Function.Injective base := fun _ _ => Sum.inl.inj
  have ai : Function.Injective (fun j => arm j 0) := by
    intro i j h
    simpa [arm] using h
  have dis : Disjoint (R.image base) (T.image (fun j => arm j 0)) := by
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    simp [base,arm] at hc'
  have size : (exBuild R T).card = r+s := by
    rw [exBuild, card_union_of_disjoint dis, card_image_of_injective _ bi,
      card_image_of_injective _ ai, hr, hs]
  have tr : roots ∩ exBuild R T = R.image base := by
    ext c
    rw [mem_inter, exBuild, mem_union]
    constructor
    · rintro ⟨hc,h | h⟩
      · exact h
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hc
        simp [base,arm] at h
    intro h
    exact ⟨image_subset_image (subset_univ R) h,Or.inl h⟩
  have balance : x (exBuild R T) + r = 160 := by
    have ha := card_sdiff_add_card_inter roots (exBuild R T)
    have count : roots.card = 160 := by
      rw [roots,card_image_of_injective _ bi,card_univ,Fintype.card_fin]
    rw [tr,card_image_of_injective _ bi,hr,count] at ha
    exact ha
  have taken : t (exBuild R T) = s := by
    have hf : (univ.filter fun j : Fin 43 => (wings j ∩ exBuild R T).Nonempty) = T := by
      ext j
      rw [mem_filter, and_iff_right (mem_univ _)]
      constructor
      · rintro ⟨c,hc⟩
        obtain ⟨hw,hv⟩ := mem_inter.mp hc
        simp only [wings,mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl
        · simpa [exBuild,base,arm] using hv
        · simp [exBuild,base,arm] at hv
      · intro hj
        exact ⟨arm j 0,mem_inter.mpr ⟨by simp [wings],
          mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)⟩⟩
    rw [t,hf,hs]
  have sh := shape (exBuild R T)
  have co := covered (exBuild R T)
  exact ⟨size, by omega, taken, by omega⟩

private def early0 : Finset C := roots
private def late0 : Finset C := exBuild univ (Iio (⟨40,by decide⟩ : Fin 43))
private def early1 : Finset C :=
  exBuild (Iio (⟨157,by decide⟩ : Fin 160)) (Iio (⟨3,by decide⟩ : Fin 43))
private def late1 : Finset C := exBuild (Iio (⟨157,by decide⟩ : Fin 160)) univ

private lemma ex0 :
    ∃ U V : Finset C, U.card = 160 ∧ U ⊆ V ∧ V.card = 200 ∧
      x U = 0 ∧ t U = 0 ∧ u U = 0 ∧ x V = 0 ∧ t V = 40 ∧ u V = 0 := by
  have h := exCounts univ ∅ 160 0 (by simp) rfl
  rw [show exBuild univ ∅ = early0 by simp [exBuild,early0,roots]] at h
  have k := exCounts univ (Iio (⟨40,by decide⟩ : Fin 43)) 160 40
    (by simp) (Fin.card_Iio _)
  have inc : early0 ⊆ late0 := subset_union_left
  exact ⟨early0,late0,h.1,inc,k.1,h.2.1,h.2.2.1,h.2.2.2,k.2⟩

private lemma ex1 :
    ∃ U V : Finset C, U.card = 160 ∧ U ⊆ V ∧ V.card = 200 ∧
      x U = 3 ∧ t U = 3 ∧ u U = 0 ∧ x V = 3 ∧ t V = 43 ∧ u V = 0 := by
  let R := Iio (⟨157,by decide⟩ : Fin 160)
  let T := Iio (⟨3,by decide⟩ : Fin 43)
  have h := exCounts R T 157 3 (Fin.card_Iio _) (Fin.card_Iio _)
  have k := exCounts R univ 157 43 (Fin.card_Iio _) (by simp)
  have inc : early1 ⊆ late1 := by
    change exBuild R T ⊆ exBuild R univ
    unfold exBuild
    exact union_subset_union (Subset.refl _) (image_subset_image (subset_univ T))
  exact ⟨early1,late1,h.1,inc,k.1,h.2.1,h.2.2.1,h.2.2.2,k.2⟩


private lemma offTouch (W : Finset C) (off : u W = 0) (i : Fin 160) :
    touch i ∩ W = ∅ := by
  have sub : touch i ⊆ links := image_subset_image (filter_subset _ _)
  have emp : links ∩ W = ∅ := card_eq_zero.mp off
  apply eq_empty_of_forall_notMem
  intro c h
  obtain ⟨hi,hw⟩ := mem_inter.mp h
  have hc : c ∈ links ∩ W := mem_inter.mpr ⟨sub hi,hw⟩
  rw [emp] at hc
  exact notMem_empty _ hc

private lemma offRows (W : Finset C) (off : u W = 0) : gross W = rows W := by
  simp only [gross, rows, row, union_inter_distrib_right, offTouch W off, union_empty]

private lemma slDegree (c : C) :
    (univ.filter fun i => c ∈ touch i).card ≤ 3 * (if c ∈ links then 1 else 0) := by
  rcases c with b | r
  · simp [touch, link]
  rcases r with a | p
  · simp [touch, link]
  have hl : link p ∈ links := mem_image_of_mem link (mem_univ p)
  change (univ.filter fun i => link p ∈ touch i).card ≤ 3 * (if link p ∈ links then 1 else 0)
  rw [if_pos hl, mul_one]
  let S := univ.filter fun i => link p ∈ touch i
  have info (i : Fin 160) (hi : i ∈ S) : p.card = 3 ∧ i ∈ p := by
    have hm : link p ∈ touch i := (mem_filter.mp hi).2
    rw [touch, mem_image] at hm
    obtain ⟨q,hq,e⟩ := hm
    have eq : q = p := by simpa [link] using e
    subst q
    exact (mem_filter.mp hq).2
  change S.card ≤ 3
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    have sub : S ⊆ p := fun k hk => (info k hk).2
    exact (card_le_card sub).trans (info i hi).1.le
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma slCount (W : Finset C) :
    (∑ i, ((touch i ∩ W).card : ℚ)) ≤ 3 * (u W : ℚ) := by
  have h : (∑ i, (touch i ∩ W).card) ≤ 3 * u W := by
    have eq (S : Finset C) : (S ∩ W).card = ∑ c ∈ W, if c ∈ S then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, inter_comm]
    simp only [u, eq]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [← card_filter]
    exact slDegree c
  exact_mod_cast h

private lemma slRowCard (W : Finset C) (j : Fin 43) (i : Fin 160) :
    (row j i ∩ W).card =
      (insert (base i) (wings j) ∩ W).card + (touch i ∩ W).card := by
  rw [row, union_inter_distrib_right]
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro c h k
  have hb := (mem_inter.mp h).1
  have ht := (mem_inter.mp k).1
  rw [touch, mem_image] at ht
  obtain ⟨p,_,rfl⟩ := ht
  simp [link, base, wings, arm] at hb

private lemma slHarm (k n : ℕ) (d : ℚ) (hd : 0 ≤ d) (bonus : k = 0 → d = 1) :
    harmonic (k+n) ≤ harmonic k + (n : ℚ)/2 + d/2 := by
  induction n with
  | zero =>
    rw [Nat.add_zero, Nat.cast_zero]
    linarith only [hd]
  | succ n ih =>
    by_cases hz : k+n = 0
    · have hk : k = 0 := by omega
      have hn : n = 0 := by omega
      rw [bonus hk, hk, hn]
      norm_num [harmonic, sum_range_succ]
    have h2 : (2 : ℚ) ≤ ((k+n+1 : ℕ) : ℚ) := by
      exact_mod_cast (show 2 ≤ k+n+1 by omega)
    have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 2) h2
    rw [Nat.add_succ, harmonic_succ]
    push_cast at hi ⊢
    linarith only [hi, ih]

private lemma slHarmWeak (k n : ℕ) : harmonic (k+n) ≤ harmonic k + (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (1 : ℚ) ≤ ((k+n+1 : ℕ) : ℚ) := by
      exact_mod_cast (show 1 ≤ k+n+1 by omega)
    rw [Nat.add_succ, harmonic_succ, Nat.cast_succ n, ← add_assoc]
    exact add_le_add ih (inv_le_one_of_one_le₀ h)

private def slI (W : Finset C) (i : Fin 160) : ℚ := if base i ∈ W then 0 else 1
private def slJ (W : Finset C) (j : Fin 43) : ℚ := if (wings j ∩ W).Nonempty then 0 else 1

private lemma slMissing {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ i, if P i then (0 : ℚ) else 1) =
      (Fintype.card α : ℚ) - (univ.filter P).card := by
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at h
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_one, eq_sub_iff_add_eq, add_comm]
  exact_mod_cast h

private lemma slSum (W : Finset C) (p q : ℚ) (hp : 0 ≤ p)
    (bound : ∀ j i, harmonic (row j i ∩ W).card ≤
      harmonic (insert (base i) (wings j) ∩ W).card +
        p * ((touch i ∩ W).card : ℚ) + q * slJ W j * slI W i) :
    gross W ≤ rows W + 129/100 * p * (u W : ℚ) + q/100 * (43 - (t W : ℚ)) * x W := by
  have hi : (∑ i, slI W i) = (x W : ℚ) := by
    unfold slI
    rw [slMissing (fun i => base i ∈ W), Fintype.card_fin, sub_eq_iff_eq_add, add_comm]
    exact_mod_cast (rootsCount W).symm
  have hj : (∑ j, slJ W j) = 43 - (t W : ℚ) := by
    unfold slJ t
    rw [slMissing (fun j => (wings j ∩ W).Nonempty), Fintype.card_fin]
    norm_num
  have one (j : Fin 43) :
      (∑ i, harmonic (row j i ∩ W).card) ≤
        (∑ i, harmonic (insert (base i) (wings j) ∩ W).card) +
          p * (3 * (u W : ℚ)) + q * slJ W j * x W := by
    have h := sum_le_sum (s := univ) fun i _ => bound j i
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hi] at h
    exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (slCount W) hp)) le_rfl)
  have h := sum_le_sum (s := univ) fun j _ => one j
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul, ← mul_sum, hj] at h
  push_cast at h
  unfold gross rows
  linarith only [h]

private lemma grossBound (W : Finset C) :
    gross W ≤ rows W + 129/200*(u W:ℚ) + (43-(t W:ℚ))/200 * x W := by
  refine le_trans (slSum W (1/2) (1/2) (by norm_num) ?_) (le_of_eq (by ring))
  intro j i
  have nn : 0 ≤ slJ W j * slI W i := by
    unfold slJ slI
    split_ifs <;> norm_num
  have bonus : (insert (base i) (wings j) ∩ W).card = 0 → slJ W j * slI W i = 1 := by
    intro z
    have none := eq_empty_iff_forall_notMem.mp (card_eq_zero.mp z)
    have ni : base i ∉ W := fun h => none _ (mem_inter.mpr ⟨mem_insert_self _ _,h⟩)
    have nj : ¬ (wings j ∩ W).Nonempty := by
      rintro ⟨c,h⟩
      obtain ⟨hc,hw⟩ := mem_inter.mp h
      exact none c (mem_inter.mpr ⟨mem_insert_of_mem hc,hw⟩)
    simp [slI, slJ, ni, nj]
  rw [slRowCard]
  linarith only [slHarm _ (touch i ∩ W).card _ nn bonus]

private lemma grossWeak (W : Finset C) :
    gross W ≤ rows W + 129/100*(u W:ℚ) := by
  refine le_trans (slSum W 1 0 (by norm_num) ?_) (le_of_eq (by ring))
  intro j i
  rw [slRowCard, one_mul, zero_mul, zero_mul, add_zero]
  exact slHarmWeak _ _


private lemma gsRepresent {n m k ℓ : ℕ} {X : Type}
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

private lemma gsRow (W : Finset C) (off : u W = 0) (j : Fin 43) (i : Fin 160)
    (noWing : ¬ (wings j ∩ W).Nonempty) : row j i ∩ W ⊆ {base i} := by
  rw [row,union_inter_distrib_right,offTouch W off i,union_empty]
  intro a ha
  obtain ⟨ha,hw⟩ := mem_inter.mp ha
  rcases mem_insert.mp ha with eq | hwg
  · exact mem_singleton.mpr eq
  · exact False.elim (noWing ⟨a,mem_inter.mpr ⟨hwg,hw⟩⟩)

private lemma groupLate {n m : ℕ} (f : Panel ≃ Fin n) (g : C ≃ Fin m)
    (hn : n = 2560000) (A : Fin n → Finset (Fin m))
    (ap : ∀ v, A (f v) = (form v).image g) (W : Finset C) (off : u W = 0)
    (late : ∀ G, is_ejr_cohesive_group A 200 2 G → ∃ i ∈ G, 2 ≤ (A i ∩ (W.image g)).card) :
    t W = 43 := by
  have covered (j : Fin 43) : (wings j ∩ W).Nonempty := by
    let H := (univ : Finset (Fin 160 × Fin 160))
    let p : Fin 160 × Fin 160 → Panel := fun z => .inr (j,z.1,z.2)
    have inj : Function.Injective p := by
      intro a b h
      simp only [p,Sum.inr.injEq] at h
      exact (Prod.mk.inj h).2
    have sz : 2 * n ≤ H.card * 200 := by
      unfold H
      rw [hn,card_univ,Fintype.card_prod,Fintype.card_fin]
    have dc : (wings j).card = 2 := by
      unfold wings
      exact card_pair (by simp [arm])
    have share (z) (_ : z ∈ H) : wings j ⊆ form (p z) := by
      change wings j ⊆ row j z.1
      unfold row
      exact (subset_insert _ _).trans subset_union_left
    obtain ⟨z,_,good⟩ := gsRepresent f g A ap W late H p inj sz (wings j) dc share
    by_contra miss
    change 2 ≤ (row j z.1 ∩ W).card at good
    have bad := good.trans (card_le_card (gsRow W off j z.1 miss))
    rw [card_singleton] at bad
    omega
  have allRows : (univ.filter fun j => (wings j ∩ W).Nonempty) = univ :=
    filter_eq_self.mpr (fun j _ => covered j)
  unfold t
  rw [allRows,card_univ,Fintype.card_fin]

private lemma groupEarly {n m : ℕ} (f : Panel ≃ Fin n) (g : C ≃ Fin m)
    (hn : n = 2560000) (A : Fin n → Finset (Fin m))
    (ap : ∀ v, A (f v) = (form v).image g) (W : Finset C) (off : u W = 0)
    (miss : 3 ≤ x W)
    (jr : ∀ G, is_ejr_cohesive_group A 160 1 G → ∃ i ∈ G, 1 ≤ (A i ∩ (W.image g)).card) :
    10 ≤ t W := by
  by_contra! small
  let B := univ.filter fun i => base i ∈ W
  let J := univ.filter fun j => (wings j ∩ W).Nonempty
  have three : 3 ≤ (Bᶜ).card := by
    have count : B.card + x W = 160 := rootsCount W
    rw [card_compl,Fintype.card_fin]
    omega
  have many : 34 ≤ (Jᶜ).card := by
    change J.card < 10 at small
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨I,hI,cI⟩ := exists_subset_card_eq three
  obtain ⟨R,hR,cR⟩ := exists_subset_card_eq many
  let H := R ×ˢ (I ×ˢ (univ : Finset (Fin 160)))
  let p : Fin 43 × Fin 160 × Fin 160 → Panel := fun z => .inr (z.1,z.2.1,z.2.2)
  have inj : Function.Injective p := by
    intro a b h
    simpa only [p,Sum.inr.injEq] using h
  have sz : 1 * n ≤ H.card * 160 := by
    unfold H
    rw [hn,card_product,card_product,cR,cI,card_univ,Fintype.card_fin]
    decide
  have share (z) (hz : z ∈ H) : {link I} ⊆ form (p z) := by
    have hi : z.2.1 ∈ I := (mem_product.mp (mem_product.mp hz).2).1
    change {link I} ⊆ row z.1 z.2.1
    unfold row
    apply singleton_subset_iff.mpr
    apply mem_union.mpr
    right
    unfold touch
    exact mem_image_of_mem link (mem_filter.mpr ⟨mem_univ _,cI,hi⟩)
  obtain ⟨z,hz,good⟩ := gsRepresent f g A ap W jr H p inj sz {link I} (card_singleton _) share
  have nh : ¬ (wings z.1 ∩ W).Nonempty := fun h =>
    (mem_compl.mp (hR (mem_product.mp hz).1)) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have nb : base z.2.1 ∉ W := fun h =>
    (mem_compl.mp (hI (mem_product.mp (mem_product.mp hz).2).1)) (mem_filter.mpr ⟨mem_univ _,h⟩)
  change 1 ≤ (row z.1 z.2.1 ∩ W).card at good
  obtain ⟨a,ha⟩ := card_pos.mp good
  have eq : a = base z.2.1 := mem_singleton.mp (gsRow W off z.1 z.2.1 nh ha)
  exact nb (eq ▸ (mem_inter.mp ha).2)


private lemma noLink (W : Finset C) (off : u W = 0) :
    pay W = part roots - (x W:ℚ) - (57/32000)*(x W:ℚ)*((x W:ℚ)-1) +
      (4/5+(x W:ℚ)/200)*(t W:ℚ) +
      (8/15+(x W:ℚ)/600)*((e W:ℚ)-(t W:ℚ)) := by
  rw [← partFormula,pay,offRows W off]
  rfl

private lemma upper (W : Finset C) :
    part W ≤ part roots - (x W:ℚ) - (57/32000)*(x W:ℚ)*((x W:ℚ)-1) +
      4/5*(e W:ℚ) + (x W:ℚ)*(t W:ℚ)/200 := by
  have le : (x W:ℚ) ≤ 160 := by exact_mod_cast (bounds W).1
  have te : (t W:ℚ) ≤ e W := by exact_mod_cast covered W
  rw [partFormula]
  linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr te)]

private lemma withLink (W : Finset C) (pos : 0 < u W) :
    pay W < part roots + 4/5*((W.card:ℚ)-160) := by
  have st : (W.card:ℚ)+x W = 160+(e W:ℚ)+u W := by exact_mod_cast shape W
  have one : (1:ℚ) ≤ u W := by exact_mod_cast (show 1 ≤ u W from pos)
  have top := upper W
  unfold part at top
  unfold pay part
  linarith only [top,st,one,grossBound W,sq_nonneg (114*(x W:ℚ)-537)]

private lemma earlyBound (W : Finset C) (hw : W.card = 160) (off : u W = 0) :
    pay W ≤ part roots ∧ (10 ≤ t W → pay W < part roots - 1) := by
  have sx := shape W
  have tx := covered W
  have ee : e W = x W := by omega
  have te : (t W:ℚ) ≤ x W := by rw [← ee]; exact_mod_cast tx
  have tx' : (t W:ℚ) ≤ 43 := by exact_mod_cast (bounds W).2.2
  have xn : (0:ℚ) ≤ x W := Nat.cast_nonneg _
  have h := upper W
  rw [ee] at h
  have pp : pay W = part W := by rw [pay,offRows W off]; rfl
  rw [pp]
  constructor
  · by_cases h1 : (x W:ℚ) ≤ 43
    · linarith only [h,xn,mul_le_mul_of_nonneg_left te xn,
        mul_nonneg xn (sub_nonneg.mpr h1)]
    linarith only [h,not_le.mp h1,mul_le_mul_of_nonneg_left tx' xn,sq_nonneg ((x W:ℚ)-43)]
  intro ht
  have low : (10:ℚ) ≤ x W := by exact_mod_cast (show 10 ≤ x W by omega)
  by_cases h1 : (x W:ℚ) ≤ 43
  · linarith only [h,low,h1,mul_le_mul_of_nonneg_left te xn,
      mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h1)]
  linarith only [h,not_le.mp h1,mul_le_mul_of_nonneg_left tx' xn,sq_nonneg ((x W:ℚ)-43)]

private lemma lateBound (W : Finset C) (hw : W.card = 200) (off : u W = 0)
    (hit : t W = 43) :
    3 ≤ x W ∧ pay W ≤ part roots + 32 + 549/16000 := by
  have st := shape W
  have te := covered W
  have lo : 3 ≤ x W := by omega
  refine ⟨lo,?_⟩
  rw [noLink W off,hit,show e W = x W + 40 by omega]
  push_cast
  have lo' : (3:ℚ) ≤ x W := by exact_mod_cast lo
  linarith only [lo',sq_nonneg ((x W:ℚ)-3)]

private lemma direct0 : ∃ S T : Finset C, S.card = 160 ∧ S ⊆ T ∧ T.card = 200 ∧
    pay S = part roots ∧ pay T = part roots + 32 := by
  obtain ⟨S,T,a,b,c,d,h,f,i,j,k⟩ := ex0
  have p := shape S
  have q := shape T
  refine ⟨S,T,a,b,c,?_,?_⟩
  · rw [noLink S f,d,h,show e S = 0 by omega]
    norm_num
  rw [noLink T k,i,j,show e T = 40 by omega]
  push_cast
  ring

private lemma direct1 : ∃ S T : Finset C, S.card = 160 ∧ S ⊆ T ∧ T.card = 200 ∧
    part roots - 1 < pay S ∧ pay T = part roots + 32 + 549/16000 := by
  obtain ⟨S,T,a,b,c,d,h,f,i,j,k⟩ := ex1
  have p := shape S
  have q := shape T
  refine ⟨S,T,a,b,c,?_,?_⟩
  · rw [noLink S f,d,h,show e S = 3 by omega]
    push_cast
    linarith only
  rw [noLink T k,i,j,show e T = 43 by omega]
  push_cast
  ring

private lemma low (c : C) : pay {c} < 2 := by
  have z : part (∅ : Finset C) = 0 := by simp [part,front,rows]
  have zx : x (∅ : Finset C) = 160 := by simpa [base] using rootsCount ∅
  have zr := partFormula ∅
  rw [zx,z] at zr
  norm_num [e,t] at zr
  have s := shape {c}
  rw [card_singleton] at s
  have r := (bounds {c}).1
  have h := covered {c}
  have cases : (x {c} = 159 ∧ e {c} = 0 ∧ t {c} = 0 ∧ u {c} = 0) ∨
      (x {c} = 160 ∧ e {c} = 0 ∧ t {c} = 0 ∧ u {c} = 1) ∨
      (x {c} = 160 ∧ e {c} = 1 ∧ t {c} = 0 ∧ u {c} = 0) ∨
      (x {c} = 160 ∧ e {c} = 1 ∧ t {c} = 1 ∧ u {c} = 0) := by omega
  have p := partFormula {c}
  unfold part at p zr
  have q := grossWeak {c}
  unfold pay
  rcases cases with ⟨a,b,d,k⟩|⟨a,b,d,k⟩|⟨a,b,d,k⟩|⟨a,b,d,k⟩ <;>
    rw [a,b,d] at p <;> rw [k] at q <;> push_cast at p q <;> linarith only [p,q,zr]


variable {n m : ℕ}

private def points (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) : ℚ :=
  (∑ i, harmonic (A i ∩ W).card)/16000

private lemma pull {P : Type} [Fintype P] (f : P ≃ Fin n) (g : C ≃ Fin m) (F : P → Finset C)
    (A : Fin n → Finset (Fin m)) (ap : ∀ v, A (f v) = (F v).image g)
    (p : Finset C → ℚ) (val : ∀ W, (∑ v, harmonic (F v ∩ W).card)/16000 = p W)
    (W : Finset C) : points A (W.image g) = p W := by
  unfold points
  rw [← val W, ← Equiv.sum_comp f]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [ap, ← image_inter _ _ g.injective,card_image_of_injective _ g.injective]

private lemma feasible (g : C ≃ Fin m) (hn : n = 2560000) (hm : 200 ≤ m)
    (A : Fin n → Finset (Fin m)) (low : ∀ c, points A (({c} : Finset C).image g) < 2) :
    ∃ U V, is_ejr_committee A 160 U ∧ U ⊆ V ∧ is_ejr_committee A 200 V := by
  obtain ⟨U,V,size,sub,good,rep⟩ :=
    ejr_two_sizes_crossing_bound A (by omega) (a:=160) (by omega) hm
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
  have nt : r * 2560000 ≤ G.card * 160 := by rw [← hn]; exact sz
  have high : (32000:ℚ) ≤ G.card := by exact_mod_cast (show 32000 ≤ G.card by omega)
  exfalso
  linarith only [tot,high,bad]


private lemma improve (f : Panel ≃ Fin n) (g : C ≃ Fin m) (hn : n = 2560000)
    (A : Fin n → Finset (Fin m)) (ap : ∀ v, A (f v) = (form v).image g)
    (U V : Finset C) (hu : U.card = 160) (sub : U ⊆ V) (hv : V.card = 200)
    (early : is_ejr_committee A 160 (U.image g)) (late : is_ejr_committee A 200 (V.image g)) :
    ∃ S T : Finset C, S.card = 160 ∧ S ⊆ T ∧ T.card = 200 ∧
      pay U ≤ pay S ∧ pay V ≤ pay T ∧ (pay U < pay S ∨ pay V < pay T) := by
  have uu : u U ≤ u V := card_le_card (inter_subset_inter (Subset.refl _) sub)
  rcases Nat.eq_zero_or_pos (u V) with off|pos
  · have z : u U = 0 := by omega
    have hit := groupLate f g hn A ap V off (late.2 2 (by decide))
    obtain ⟨lo,hi⟩ := lateBound V hv off hit
    have xu : x V ≤ x U := card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)
    have ten := groupEarly f g hn A ap U z (lo.trans xu) (early.2 1 le_rfl)
    obtain ⟨S,T,se,st,te,h,k⟩ := direct1
    have bet := ((earlyBound U hu z).2 ten).trans h
    exact ⟨S,T,se,st,te,bet.le,hi.trans k.ge,Or.inl bet⟩
  obtain ⟨S,T,se,st,te,h,k⟩ := direct0
  have a : pay U ≤ pay S := by
    rw [h]
    rcases Nat.eq_zero_or_pos (u U) with z|p
    · exact (earlyBound U hu z).1
    have b := withLink U p
    rw [hu] at b
    push_cast at b
    linarith only [b]
  have b := withLink V pos
  rw [hv] at b
  push_cast at b
  have bet : pay V < pay T := by linarith only [b,k]
  exact ⟨S,T,se,st,te,a,bet.le,Or.inr bet⟩

private lemma push (f : Panel ≃ Fin n) (g : C ≃ Fin m) (hn : n = 2560000)
    (A : Fin n → Finset (Fin m)) (ap : ∀ v, A (f v) = (form v).image g)
    (X Y : Finset (Fin m)) (hx : is_ejr_committee A 160 X) (sub : X ⊆ Y)
    (hy : is_ejr_committee A 200 Y) :
    ∃ S T : Finset (Fin m), S.card = 160 ∧ S ⊆ T ∧ T.card = 200 ∧
      points A X ≤ points A S ∧ points A Y ≤ points A T ∧
      (points A X < points A S ∨ points A Y < points A T) := by
  let U := X.image g.symm
  let V := Y.image g.symm
  have ux : U.image g = X := by simp [U,image_image]
  have vy : V.image g = Y := by simp [V,image_image]
  have us : U.card = 160 := (card_image_of_injective _ g.symm.injective).trans hx.1
  have vs : V.card = 200 := (card_image_of_injective _ g.symm.injective).trans hy.1
  obtain ⟨S,T,s,st,t',e⟩ := improve f g hn A ap U V us (image_subset_image sub) vs
    (ux.symm ▸ hx) (vy.symm ▸ hy)
  refine ⟨S.image g,T.image g,by rw [card_image_of_injective _ g.injective,s],
    image_subset_image st,by rw [card_image_of_injective _ g.injective,t'],?_⟩
  rw [← ux,← vy]
  simp only [pull f g form A ap pay fVal]
  exact e

end
end EJRSolo

open EJRSolo

theorem ejr_nested_harmonic_domination :
    ∃ n m : ℕ, 0 < n ∧ 200 ≤ m ∧ ∃ A : Fin n → Finset (Fin m),
      (∃ U V, is_ejr_committee A 160 U ∧ U ⊆ V ∧ is_ejr_committee A 200 V) ∧
      ∀ U V, is_ejr_committee A 160 U → U ⊆ V → is_ejr_committee A 200 V →
        ∃ S T : Finset (Fin m), S.card = 160 ∧ S ⊆ T ∧ T.card = 200 ∧
          let H : Finset (Fin m) → ℚ := fun W => (∑ i, harmonic (A i ∩ W).card)/16000
          H U ≤ H S ∧ H V ≤ H T ∧ (H U < H S ∨ H V < H T) := by
  have sa : Fintype.card Panel = 2560000 := by norm_num [Panel]
  have sm : 200 ≤ Fintype.card C := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨n,hn,⟨f⟩⟩ : ∃ n : ℕ, n = 2560000 ∧ Nonempty (Panel ≃ Fin n) :=
    ⟨2560000,rfl,⟨Fintype.equivFinOfCardEq sa⟩⟩
  obtain ⟨m,hm,⟨g⟩⟩ : ∃ m : ℕ, 200 ≤ m ∧ Nonempty (C ≃ Fin m) :=
    ⟨_,sm,⟨Fintype.equivFin C⟩⟩
  let A := fun j => (form (f.symm j)).image g
  have ap : ∀ v, A (f v) = (form v).image g := by intro v; simp only [A,f.symm_apply_apply]
  refine ⟨n,m,by omega,hm,A,?_,push f g hn A ap⟩
  apply feasible g hn hm A
  intro c
  rw [pull f g form A ap pay fVal]
  exact low c
