import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr

/-!
# ejr_reachable_pav_stuck

Topic: social_choice   Node: d94630f26748

Provenance: original. Related work: OP-22, IN-3090, arXiv:2007.01795 Q2. Experiment 90127. Answers the reachable harmonic optimum question tested in J-3128 (83674). Contrast the unconstrained optimum in ejr_pav_four_window, arXiv:1407.8269 Theorem 10 and arXiv:2302.01989 Proposition 8. Related impossibility under weak Pareto optimality in arXiv:2612.35194 Theorem 3. Here scores are compared under an earlier EJR constraint and a single further step is impossible for every maximizer under that constraint.

There is a profile on 164032 voters with at least 352 candidates and a monotone family P of candidate sets indexed by natural numbers such that P(k) is an EJR committee of size k for every k through 351. For every size-351 committee W containing an EJR committee of size 134, the sum of harmonic numbers of voter approval counts in W is at most that of P(351). The inequality is strict whenever W is contained in any EJR committee of size 352.
-/

namespace EJRTri
open Finset

lemma minimumCheap {m : ℕ} (A : Fin 164032 → Finset (Fin m))
    (f : Fin m → Finset (Fin 932)) (block : Fin 932 → Finset (Fin 164032))
    (bsize : ∀ i, (block i).card = 175)
    (bdis : ∀ i j, i ≠ j → Disjoint (block i) (block j))
    (ap : ∀ i, ∀ v ∈ block i, ∀ c, c ∈ A v ↔ i ∈ f c)
    (covers : ∀ G : Finset (Fin 932), G.card = 7 → ∃ c, G ⊆ f c)
    (cheap : Finset (Fin m)) (cheapBound : ∀ c ∈ cheap, (f c).card ≤ 7)
    (otherBound : ∀ T : Finset (Fin m), Disjoint T cheap →
      (T.biUnion f).card ≤ 4*(T.card+89))
    (U W : Finset (Fin m)) (jr : is_ejr_committee A 134 U) (sub : U ⊆ W) :
    12 ≤ (W ∩ cheap).card := by
  classical
  have covered : 926 ≤ (U.biUnion f).card := by
    by_contra! few
    have room : 7 ≤ ((univ : Finset (Fin 932)) \ U.biUnion f).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨G, unused, seven⟩ := exists_subset_card_eq room
    obtain ⟨c, common⟩ := covers G seven
    have size : (G.biUnion block).card = 7 * 175 := by
      rw [card_biUnion (fun i _ j _ ne => bdis i j ne)]
      calc
        _ = ∑ _i ∈ G, (175 : ℕ) := sum_congr rfl fun i _ => bsize i
        _ = 7 * 175 := by rw [sum_const, smul_eq_mul, seven]
    have cohesive : is_ejr_cohesive_group A 134 1 (G.biUnion block) := by
      constructor
      · rw [size]
        omega
      · apply card_pos.mpr
        refine ⟨c, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        intro v hv
        obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
        exact (ap i v vi c).mpr (common hi)
    obtain ⟨v, hv, gain⟩ := jr.2 1 (by omega) _ cohesive
    obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < (A v ∩ U).card from gain)
    obtain ⟨av, du⟩ := mem_inter.mp hd
    exact (mem_sdiff.mp (unused hi)).2 (mem_biUnion.mpr ⟨d, du, (ap i v vi d).mp av⟩)
  have splitU : U.biUnion f ⊆ (U \ cheap).biUnion f ∪ (U ∩ cheap).biUnion f := by
    intro i hi
    obtain ⟨c, cu, ic⟩ := mem_biUnion.mp hi
    by_cases low : c ∈ cheap
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c, mem_inter.mpr ⟨cu, low⟩, ic⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_sdiff.mpr ⟨cu, low⟩, ic⟩)
  have total := (card_le_card splitU).trans (card_union_le _ _)
  have upper := otherBound (U \ cheap) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  have lower := card_biUnion_le_card_mul (U ∩ cheap) f 7
    (fun c hc => cheapBound c (mem_inter.mp hc).2)
  have parts := card_sdiff_add_card_inter U cheap
  have count := jr.1
  have inc : U ∩ cheap ⊆ W ∩ cheap := by
    intro c hc
    exact mem_inter.mpr ⟨sub (mem_inter.mp hc).1, (mem_inter.mp hc).2⟩
  exact le_trans (by omega : 12 ≤ (U ∩ cheap).card) (card_le_card inc)

end EJRTri

namespace EJRTri
open Finset

private lemma coverAtoms (W : Finset (Fin 932)) (U : Finset (Fin 233))
    (hu : ∀ i ∈ W, ∃ j ∈ U, i.val / 4 = j.val) : W.card ≤ 4 * U.card := by
  calc
    W.card ≤ ((U.image Fin.val) ×ˢ range 4).card := by
      apply card_le_card_of_injOn (fun i : Fin 932 => (i.val / 4, i.val % 4))
      · intro i hi
        obtain ⟨j,hj,e⟩ := hu i hi
        exact mem_product.mpr ⟨mem_image.mpr ⟨j,hj,e.symm⟩,
          mem_range.mpr (Nat.mod_lt _ (by decide))⟩
      · intro i _ j _ eq
        have h₁ : i.val / 4 = j.val / 4 := congrArg Prod.fst eq
        have h₂ : i.val % 4 = j.val % 4 := congrArg Prod.snd eq
        exact Fin.ext (by omega)
    _ ≤ 4 * U.card := by
      rw [card_product,card_range,Nat.mul_comm 4]
      exact Nat.mul_le_mul_right 4 card_image_le

private lemma coverHubs (H : Finset (Fin 233)) (h : ∀ i ∈ H, 216 ≤ i.val) :
    H.card ≤ 17 := by
  calc
    H.card ≤ (range 17).card := by
      apply card_le_card_of_injOn (fun i : Fin 233 => i.val - 216)
      · intro i _
        exact mem_range.mpr (by change i.val - 216 < 17; omega)
      · intro i hi j hj eq
        have e : i.val - 216 = j.val - 216 := eq
        have a := h i hi
        have b := h j hj
        exact Fin.ext (by omega)
    _ = 17 := card_range _

private lemma coverTriangle (W : Finset (Fin 233)) (k : ℕ)
    (h : ∀ i ∈ W, i.val < 216 ∧ i.val % 72 = k) : W.card ≤ 3 := by
  calc
    W.card ≤ (range 3).card := by
      apply card_le_card_of_injOn (fun i : Fin 233 => i.val / 72)
      · intro i hi
        have := (h i hi).1
        exact mem_range.mpr (by change i.val / 72 < 3; omega)
      · intro i hi j hj eq
        have e : i.val / 72 = j.val / 72 := eq
        have a := (h i hi).2
        have b := (h j hj).2
        exact Fin.ext (by omega)
    _ = 3 := card_range _

lemma coverCount {m : ℕ} (f : Fin m → Finset (Fin 932)) (cheap : Finset (Fin m))
    (triangle : Fin m → Fin 72) (pairs : Fin m → Finset (Fin 233))
    (size : ∀ c ∉ cheap, (pairs c).card ≤ 2)
    (loc : ∀ c ∉ cheap, ∀ i ∈ pairs c, i.val < 216 → i.val % 72 = (triangle c).val)
    (sub : ∀ c ∉ cheap, ∀ i ∈ f c, ∃ j ∈ pairs c, i.val / 4 = j.val)
    (T : Finset (Fin m)) (dis : Disjoint T cheap) :
    (T.biUnion f).card ≤ 4*(T.card+89) := by
  have out (c : Fin m) (hc : c ∈ T) : c ∉ cheap := disjoint_left.mp dis hc
  let U := T.biUnion pairs
  let H := U.filter fun i => 216 ≤ i.val
  let S (j : Fin 72) := T.filter fun c => triangle c = j
  let L (j : Fin 72) := ((S j).biUnion pairs).filter fun i => i.val < 216
  have hub : H.card ≤ 17 := coverHubs H (fun _ h => (mem_filter.mp h).2)
  have tile (j : Fin 72) : (L j).card ≤ (S j).card + 1 := by
    have three : (L j).card ≤ 3 := by
      apply coverTriangle _ j.val
      intro i hi
      obtain ⟨hi',lt⟩ := mem_filter.mp hi
      obtain ⟨c,hc,hit⟩ := mem_biUnion.mp hi'
      obtain ⟨hc',eq⟩ := mem_filter.mp hc
      exact ⟨lt,(loc c (out c hc') i hit lt).trans (congrArg Fin.val eq)⟩
    have two : (L j).card ≤ (S j).card * 2 := by
      calc
        (L j).card ≤ ((S j).biUnion pairs).card := card_le_card (filter_subset _ _)
        _ ≤ ∑ c ∈ S j, (pairs c).card := card_biUnion_le
        _ ≤ ∑ _c ∈ S j, (2 : ℕ) :=
          sum_le_sum fun c hc => size c (out c (mem_filter.mp hc).1)
        _ = _ := by rw [sum_const,smul_eq_mul]
    omega
  have total : T.card = ∑ j : Fin 72, (S j).card :=
    card_eq_sum_card_fiberwise (s := T) (t := univ) (f := triangle)
      (fun _ _ => mem_univ _)
  have tiles : (univ.biUnion L).card ≤ T.card + 72 := by
    calc
      _ ≤ ∑ j : Fin 72, (L j).card := card_biUnion_le
      _ ≤ ∑ j : Fin 72, ((S j).card + 1) := sum_le_sum fun j _ => tile j
      _ = _ := by
        rw [sum_add_distrib,← total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have included : U ⊆ H ∪ univ.biUnion L := by
    intro i hi
    by_cases lt : i.val < 216
    · obtain ⟨c,hc,hit⟩ := mem_biUnion.mp hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨triangle c,mem_univ _,
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,rfl⟩,hit⟩,lt⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,le_of_not_gt lt⟩)
  have cap : U.card ≤ T.card + 89 := by
    have h := (card_le_card included).trans (card_union_le _ _)
    omega
  refine le_trans (coverAtoms _ U ?_) (Nat.mul_le_mul_left 4 cap)
  intro i hi
  obtain ⟨c,hc,hit⟩ := mem_biUnion.mp hi
  obtain ⟨j,hj,eq⟩ := sub c (out c hc) i hit
  exact ⟨j,mem_biUnion.mpr ⟨c,hc,hj⟩,eq⟩

end EJRTri

namespace EJRTri
open Finset

private lemma priceMainSlope (u : ℕ) :
    3 * harmonic u + 3 ≤ 3 * harmonic 3 + (u : ℚ) := by
  induction u with
  | zero => norm_num [harmonic, sum_range_succ]
  | succ u ih =>
    by_cases h : u < 2
    · interval_cases u <;> norm_num [harmonic, sum_range_succ]
    have d : (3 : ℚ) ≤ ((u + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 3 ≤ u + 1 by omega)
    have e : ((u + 1 : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) d
    rw [harmonic_succ]
    push_cast at e ⊢
    linarith only [e, ih]

private lemma priceOtherSlope (u : ℕ) : harmonic u ≤ (u : ℚ) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    have d : (1 : ℚ) ≤ ((u + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 1 ≤ u + 1 by omega)
    have e : ((u + 1 : ℕ) : ℚ)⁻¹ ≤ 1 / 1 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) d
    rw [harmonic_succ]
    push_cast at e ⊢
    linarith only [e, ih]

private lemma priceInc {n m : ℕ} (A : Fin n → Finset (Fin m))
    (S : Finset (Fin n)) (U : Finset (Fin m)) :
    (∑ i ∈ S, (A i ∩ U).card) =
      ∑ c ∈ U, (S.filter fun i => c ∈ A i).card := by
  have eq (i : Fin n) : (A i ∩ U).card =
      ∑ c ∈ U, if c ∈ A i then 1 else (0 : ℕ) := by
    rw [← card_filter, filter_mem_eq_inter, inter_comm]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [card_filter]

private lemma priceSlope {n m : ℕ} (A : Fin n → Finset (Fin m))
    (main : Finset (Fin n)) (W U : Finset (Fin m))
    (steady : ∀ i ∈ main, (A i ∩ W).card = 3)
    (outside : ∀ i ∉ main, (A i ∩ W).card = 0)
    (k : ℕ)
    (bd : (∑ i ∈ main, (A i ∩ U).card) +
      3 * (∑ i ∈ univ \ main, (A i ∩ U).card) + 2 * k ≤ 3 * main.card) :
    EJRHarm.score A U ≤ EJRHarm.score A W ∧
      (0 < k → EJRHarm.score A U < EJRHarm.score A W) := by
  have hm : (∑ i ∈ main, (3 * harmonic (A i ∩ U).card + 3)) ≤
      ∑ i ∈ main, (3 * harmonic (A i ∩ W).card + ((A i ∩ U).card : ℚ)) := by
    apply sum_le_sum
    intro i hi
    rw [steady i hi]
    exact priceMainSlope _
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, nsmul_eq_mul, ← Nat.cast_sum] at hm
  have ho : (∑ i ∈ univ \ main, harmonic (A i ∩ U).card) ≤
      ∑ i ∈ univ \ main, (harmonic (A i ∩ W).card + ((A i ∩ U).card : ℚ)) := by
    apply sum_le_sum
    intro i hi
    rw [outside i (mem_sdiff.mp hi).2, harmonic_zero, zero_add]
    exact priceOtherSlope _
  rw [sum_add_distrib, ← Nat.cast_sum] at ho
  have split (T : Finset (Fin m)) :
      (∑ i ∈ univ \ main, harmonic (A i ∩ T).card) +
        (∑ i ∈ main, harmonic (A i ∩ T).card) = EJRHarm.score A T :=
    sum_sdiff (f := fun i => harmonic (A i ∩ T).card) (subset_univ main)
  have hq : ((∑ i ∈ main, (A i ∩ U).card : ℕ) : ℚ) +
      3 * ((∑ i ∈ univ \ main, (A i ∩ U).card : ℕ) : ℚ) + 2 * (k : ℚ)
      ≤ 3 * (main.card : ℚ) := by exact_mod_cast bd
  have total : 3 * EJRHarm.score A U + 2 * (k : ℚ) ≤ 3 * EJRHarm.score A W := by
    linarith only [hm, ho, split U, split W, hq]
  constructor
  · linarith only [total, Nat.cast_nonneg (α := ℚ) k]
  · intro hk
    have kp : (0 : ℚ) < k := by exact_mod_cast hk
    linarith only [total, kp]

set_option maxHeartbeats 800000 in
lemma price {m : ℕ} (A : Fin 164032 → Finset (Fin m)) (main : Finset (Fin 164032))
    (W : Finset (Fin m)) (steady : ∀ i ∈ main, (A i ∩ W).card = 3)
    (outside : ∀ i ∉ main, (A i ∩ W).card = 0) (ms : main.card = 163100)
    (base cheap party : Finset (Fin m))
    (wb : ∀ c ∈ base, (main.filter fun i => c ∈ A i).card ≤ 1400)
    (wc : ∀ c ∈ cheap, (main.filter fun i => c ∈ A i).card ≤ 1225)
    (wp : ∀ c ∈ party, (main.filter fun i => c ∈ A i).card = 0)
    (np : ∀ c ∈ party, ((univ \ main).filter fun i => c ∈ A i).card ≤ 466)
    (nw : ∀ c ∈ base ∪ cheap, ((univ \ main).filter fun i => c ∈ A i).card = 0)
    (dis : Disjoint base cheap) (other : Disjoint (base ∪ cheap) party)
    (all : (base ∪ cheap) ∪ party = univ) (U : Finset (Fin m))
    (size : U.card = 351) (many : 12 ≤ (U ∩ cheap).card) :
    EJRHarm.score A U ≤ EJRHarm.score A W ∧
      ((U ∩ party).Nonempty → EJRHarm.score A U < EJRHarm.score A W) := by
  have per (c : Fin m) :
      (main.filter fun i => c ∈ A i).card +
        3 * ((univ \ main).filter fun i => c ∈ A i).card +
        175 * (if c ∈ cheap then 1 else 0) + 2 * (if c ∈ party then 1 else 0) ≤ 1400 := by
    have hc : c ∈ (base ∪ cheap) ∪ party := all.symm ▸ mem_univ c
    rcases mem_union.mp hc with h | h
    · have hn : c ∉ party := disjoint_left.mp other h
      rw [nw c h, if_neg hn]
      rcases mem_union.mp h with hb | hl
      · rw [if_neg (disjoint_left.mp dis hb)]
        have := wb c hb
        omega
      · rw [if_pos hl]
        have := wc c hl
        omega
    · have hn : c ∉ cheap := fun he => disjoint_left.mp other (mem_union_right _ he) h
      rw [wp c h, if_neg hn, if_pos h]
      have := np c h
      omega
  have total : (∑ c ∈ U, ((main.filter fun i => c ∈ A i).card +
        3 * ((univ \ main).filter fun i => c ∈ A i).card +
        175 * (if c ∈ cheap then 1 else 0) + 2 * (if c ∈ party then 1 else 0))) ≤
      ∑ _c ∈ U, (1400 : ℕ) := sum_le_sum fun c _ => per c
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, filter_mem_eq_inter,
    sum_const, smul_eq_mul] at total
  have bd : (∑ i ∈ main, (A i ∩ U).card) +
      3 * (∑ i ∈ univ \ main, (A i ∩ U).card) + 2 * (U ∩ party).card ≤ 3 * main.card := by
    rw [priceInc A main U, priceInc A (univ \ main) U]
    omega
  obtain ⟨le, lt⟩ := priceSlope A main W U steady outside (U ∩ party).card bd
  exact ⟨le, fun h => lt (card_pos.mpr h)⟩

end EJRTri

namespace EJRTri
open Finset
private abbrev Atom := Fin 932
private abbrev Pt := Fin 233
private abbrev Day := Fin 351
private abbrev Voter := Fin 164032

-- Each atom has three specified approvals among the first 351 choices.
private def one (i : ℕ) :=
  if i / 4 < 72 then i / 4 else if i / 4 < 144 then i / 4 - 72
  else if i / 4 < 165 then 106 + (i-576)/7
  else if i / 4 < 199 then i/4 - 93
  else if i / 4 < 216 then i/4 - 81 else i/4 - 144
private def two (i : ℕ) :=
  if i / 4 < 55 then i/4 + 135 else if i / 4 < 144 then i/4 + 63
  else if i / 4 < 199 then i/4 + 63
  else if i / 4 < 216 then i/4 - 9 else i/4 - 127
private def three (i : ℕ) :=
  if i / 4 < 55 then i/4 + 207 else if i / 4 < 72 then i/4 + 262
  else if i / 4 < 144 then i/4 + 190
  else if i / 4 < 199 then i/4 + 118
  else if i / 4 < 216 then i/4 + 135 else i/4 + 118

private def early (i : Atom) : Prop := i.val / 4 < 144 ∨ 216 ≤ i.val / 4
private def tagged (a : Atom) (d : Day) : Prop :=
  d.val = one a.val ∨ d.val = two a.val ∨ d.val = three a.val
private instance (a : Atom) (d : Day) : Decidable (tagged a d) := by unfold tagged; infer_instance

private lemma times (a : Atom) :
    one a.val < two a.val ∧ two a.val < three a.val ∧ three a.val < 351 ∧
    one a.val < 135 ∧ two a.val < 262 ∧
    (early a → one a.val < 118 ∧ two a.val < 207) ∧
    (134 ≤ one a.val → a.val / 4 = 215) := by
  unfold early one two three
  split_ifs <;> omega

private def slow (d : Day) := 106 ≤ d.val ∧ d.val < 118
private instance (d : Day) : Decidable (slow d) := by unfold slow; infer_instance

private def left (d : ℕ) : ℕ :=
  if d < 72 then d else if d < 89 then d+144 else if d < 106 then d+127
  else if d < 118 then 0 else if d < 135 then d-63 else if d < 190 then d-135
  else if d < 207 then d-63 else if d < 262 then d-207 else if d < 317 then d-190
  else if d < 334 then d-262 else d-118
private def right (d : ℕ) : ℕ :=
  if d < 72 then d+72 else if d < 106 then d+93 else if d < 118 then 0
  else if d < 135 then d+81 else if d < 190 then d-63 else if d < 207 then d+9
  else if d < 262 then d-63 else if d < 317 then d-118 else if d < 334 then d-190 else d-135

private lemma leftOk (d : Day) :
    left d.val < 233 ∧ (left d.val < 144 ∨ 216 ≤ left d.val) := by
  unfold left
  split_ifs <;> omega

private lemma rightOk (d : Day) : right d.val < 233 := by
  unfold right
  split_ifs <;> omega

private lemma same (d : Day) : left d.val < 216 → left d.val % 72 = right d.val % 72 := by
  unfold left right
  split_ifs <;> omega

private def points (d : Day) : Finset Pt :=
  {⟨left d.val,(leftOk d).1⟩,⟨right d.val,rightOk d⟩}


set_option maxHeartbeats 1600000 in
private lemma located (a : Atom) (d : Day) (h : tagged a d) (hs : ¬ slow d) :
    a.val/4 = left d.val ∨ a.val/4 = right d.val := by
  unfold slow at hs
  rcases h with h | h | h
  · unfold one at h
    unfold left right
    split_ifs at h ⊢ <;> omega
  · unfold two at h
    unfold left right
    split_ifs at h ⊢ <;> omega
  · unfold three at h
    unfold left right
    split_ifs at h ⊢ <;> omega

private lemma slowBound (d : Day) (hs : slow d) :
    (univ.filter (fun a => tagged a d)).card ≤ 7 := by
  have position (a : Atom) (ha : tagged a d) :
      576 + (d.val-106)*7 ≤ a.val ∧ a.val < 576 + (d.val-106)*7 + 7 := by
    unfold slow at hs
    rcases ha with h|h|h
    · unfold one at h
      split_ifs at h <;> omega
    · unfold two at h
      split_ifs at h <;> omega
    · unfold three at h
      split_ifs at h <;> omega
  let g : Atom → ℕ := fun a => a.val - (576+(d.val-106)*7)
  have s : (univ.filter fun a => tagged a d).image g ⊆ range 7 := by
    intro y hy
    obtain ⟨a,h,rfl⟩ := mem_image.mp hy
    have := position a (mem_filter.mp h).2
    unfold g
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn g ↑(univ.filter fun a => tagged a d) := by
    intro i hi j hj e
    have := position i (mem_filter.mp hi).2
    have := position j (mem_filter.mp hj).2
    unfold g at e
    exact Fin.ext (by omega)
  simpa only [card_image_of_injOn inj,card_range] using card_le_card s

noncomputable section
private abbrev Candidates := Day ⊕ Finset Atom ⊕ Fin 2
private abbrev M := Fintype.card Candidates
private abbrev C := Fin M
private def seat : Candidates ≃ C := Fintype.equivFin Candidates
private def ticket (d : Day) : C := seat (.inl d)
private def solo (j : Fin 2) : C := seat (.inr (.inr j))

private def f (c : C) : Finset Atom :=
  match seat.symm c with
  | .inl d => univ.filter fun a => tagged a d
  | .inr (.inl G) => if G.card = 7 then G else ∅
  | .inr (.inr _) => ∅

open Classical in
private def cheap : Finset C := univ.filter fun c =>
  match seat.symm c with
  | .inl d => slow d
  | .inr (.inl _) => True
  | .inr (.inr _) => False

private def party : Finset C := univ.image solo
private def base : Finset C := univ \ (cheap ∪ party)
private def pairs (c : C) : Finset Pt :=
  match seat.symm c with
  | .inl d => points d
  | .inr _ => ∅
private def tri (c : C) : Fin 72 :=
  match seat.symm c with
  | .inl d => ⟨right d.val % 72,Nat.mod_lt _ (by decide)⟩
  | .inr _ => 0

private lemma tickInj : Function.Injective ticket := by
  intro d e eq
  exact Sum.inl.inj (seat.injective eq)

private lemma soloInj : Function.Injective solo := by
  intro d e eq
  exact Sum.inr.inj (Sum.inr.inj (seat.injective eq))

private lemma never (d : Day) (j : Fin 2) : ticket d ≠ solo j := by
  intro eq
  have bad : (Sum.inl d : Candidates) = .inr (.inr j) := seat.injective eq
  cases bad

private lemma ftick (a : Atom) (d : Day) : a ∈ f (ticket d) ↔ tagged a d := by
  simp [f,ticket]

private lemma fs (j : Fin 2) : f (solo j) = ∅ := by simp [f,solo]


private lemma fsmall (c : C) (hc : c ∈ cheap) : (f c).card ≤ 7 := by
  obtain ⟨z,rfl⟩ := seat.surjective c
  rcases z with d | (G | j)
  · have sd : slow d := by simpa [cheap] using hc
    simpa [f] using slowBound d sd
  · simp only [f,Equiv.symm_apply_apply]
    split <;> simp_all
  · rw [show seat (.inr (.inr j)) = solo j by rfl,fs,card_empty]
    exact Nat.zero_le _

private lemma enough (G : Finset Atom) (hg : G.card = 7) : ∃ c, G ⊆ f c := by
  exact ⟨seat (.inr (.inl G)),by simp [f,hg]⟩

private lemma cheapFree : Disjoint cheap party := by
  refine disjoint_left.mpr fun c hc hp => ?_
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  simp [cheap,solo] at hc

private lemma total : (base ∪ cheap) ∪ party = univ := by
  ext c
  simp only [base,mem_sdiff,mem_union,mem_univ]
  by_cases hp : c ∈ party
  · simp [hp]
  by_cases hs : c ∈ cheap <;> simp [hs,hp]

private lemma splitOne : Disjoint base cheap := by
  exact disjoint_left.mpr fun _ h hc => (mem_sdiff.mp h).2 (mem_union_left _ hc)
private lemma splitTwo : Disjoint (base ∪ cheap) party := by
  refine disjoint_left.mpr fun _ h hp => ?_
  rcases mem_union.mp h with h|h
  · exact (mem_sdiff.mp h).2 (mem_union_right _ hp)
  exact disjoint_left.mp cheapFree h hp

private lemma ps (c : C) (_ : c ∉ cheap) : (pairs c).card ≤ 2 := by
  unfold pairs
  split
  · unfold points
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  · rw [card_empty]; omega

private lemma ploc (c : C) (_ : c ∉ cheap) (i : Pt) (hi : i ∈ pairs c) (lt : i.val < 216) :
    i.val % 72 = (tri c).val := by
  unfold pairs at hi
  unfold tri
  cases e : seat.symm c with
  | inl d =>
    rw [e] at hi
    rcases mem_insert.mp hi with eq | hv
    · subst i
      exact same d lt
    · have eq := mem_singleton.mp hv
      subst i
      rfl
  | inr z => simp [e] at hi

private lemma psub (c : C) (hc : c ∉ cheap) (a : Atom) (ha : a ∈ f c) :
    ∃ j ∈ pairs c, a.val/4 = j.val := by
  obtain ⟨z,rfl⟩ := seat.surjective c
  rcases z with d | (G | j)
  · have h : ¬ slow d := by simpa [cheap] using hc
    have t := (ftick a d).mp ha
    simp only [pairs,Equiv.symm_apply_apply,points]
    rcases located a d t h with m|m
    · exact ⟨_,mem_insert_self ..,m⟩
    · exact ⟨_,mem_insert_of_mem (mem_singleton_self _),m⟩
  · simp [cheap] at hc
  · simp [f] at ha

private lemma slowLoc (c : C) (hc : c ∉ cheap) (a : Atom) (ha : a ∈ f c) (h : ¬early a) :
    ∃ j ∈ pairs c, a.val/4 = j.val ∧ 144 ≤ j.val ∧ j.val < 216 := by
  obtain ⟨j,hj,eq⟩ := psub c hc a ha
  unfold early at h
  exact ⟨j,hj,eq,by omega,by omega⟩

private lemma uniqueSlow (c : C) {i j : Pt} (hi : i ∈ pairs c) (hj : j ∈ pairs c)
    (ni : 144 ≤ i.val) (nj : 144 ≤ j.val) (li : i.val < 216) (lj : j.val < 216) : i = j := by
  unfold pairs at hi hj
  cases e : seat.symm c with
  | inl d =>
    rw [e] at hi hj
    have eq (v : Pt) (hv : v ∈ points d) (n : 144 ≤ v.val) (l : v.val < 216) :
        v = ⟨right d.val,rightOk d⟩ := by
      rcases mem_insert.mp hv with rfl | hv
      · have k := (leftOk d).2
        simp only at n l
        omega
      exact mem_singleton.mp hv
    exact (eq i hi ni li).trans (eq j hj nj lj).symm
  | inr z => simp [e] at hi

private abbrev People := (Atom × Fin 175) ⊕ (Fin 2 × Fin 466)
private def person : People ≃ Voter :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
    simp only [Fintype.card_fin]
    )
private def block (a : Atom) : Finset Voter :=
  univ.image fun j : Fin 175 => person (.inl (a,j))
private def voters (j : Fin 2) : Finset Voter :=
  univ.image fun i : Fin 466 => person (.inr (j,i))
private lemma existsMain : ∃ T : Finset Voter, T = univ.biUnion block := ⟨_,rfl⟩
private def main := Classical.choose existsMain
private lemma main_eq : main = univ.biUnion block := Classical.choose_spec existsMain
private lemma inMain {v : Voter} : v ∈ main ↔ ∃ a, v ∈ block a := by
  rw [main_eq]
  simp only [mem_biUnion,mem_univ,true_and]
private def A (v : Voter) : Finset C :=
  match person.symm v with
  | .inl (a,_) => univ.filter fun c => a ∈ f c
  | .inr (j,_) => {solo j}

private lemma bsize (a : Atom) : (block a).card = 175 := by
  have inj : Function.Injective (fun j : Fin 175 => person (.inl (a,j))) := by
    intro x y h
    exact congrArg Prod.snd (Sum.inl.inj (person.injective h))
  rw [block,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

private lemma outsize (j : Fin 2) : (voters j).card = 466 := by
  have inj : Function.Injective (fun i : Fin 466 => person (.inr (j,i))) := by
    intro x y h
    exact congrArg Prod.snd (Sum.inr.inj (person.injective h))
  rw [voters,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

private lemma bdis (a b : Atom) (h : a ≠ b) : Disjoint (block a) (block b) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,e⟩ := mem_image.mp hw
  exact h (congrArg Prod.fst (Sum.inl.inj (person.injective e.symm)))

private lemma ap (a : Atom) (v : Voter) (hv : v ∈ block a) (c : C) :
    c ∈ A v ↔ a ∈ f c := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  simp [A]

private lemma external (j : Fin 2) (v : Voter) (hv : v ∈ voters j) :
    A v = {solo j} := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  simp [A]


private lemma outside {v : Voter} (hv : v ∉ main) : ∃ j, v ∈ voters j := by
  obtain ⟨x,rfl⟩ := person.surjective v
  rcases x with ⟨a,i⟩ | ⟨j,i⟩
  · exact False.elim (hv (inMain.mpr
      ⟨a,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩))
  exact ⟨j,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

private lemma unionSize (S : Finset Atom) : (S.biUnion block).card = S.card*175 := by
  rw [card_biUnion fun i _ j _ e => bdis i j e]
  simp_rw [bsize]
  rw [sum_const,smul_eq_mul]

private lemma ms : main.card = 163100 := by
  rw [main_eq,unionSize,card_univ,Fintype.card_fin]

private lemma insideMain (c : C) : main.filter (fun i => c ∈ A i) = (f c).biUnion block := by
  ext v
  constructor
  · intro hv
    obtain ⟨vm,app⟩ := mem_filter.mp hv
    obtain ⟨a,av⟩ := inMain.mp vm
    exact mem_biUnion.mpr ⟨a,(ap a v av c).mp app,av⟩
  intro hv
  obtain ⟨a,af,av⟩ := mem_biUnion.mp hv
  exact mem_filter.mpr ⟨inMain.mpr ⟨a,av⟩,(ap a v av c).mpr af⟩

private lemma cheapPrice (c : C) (hc : c ∈ cheap) :
    (main.filter fun i => c ∈ A i).card ≤ 1225 := by
  rw [insideMain,unionSize]
  have := fsmall c hc
  omega

private lemma basePrice (c : C) (hc : c ∈ base) :
    (main.filter fun i => c ∈ A i).card ≤ 1400 := by
  have no (h : c ∈ cheap) := disjoint_left.mp splitOne hc h
  have x := coverAtoms (f c) (pairs c) (psub c no)
  have y := ps c no
  rw [insideMain,unionSize]
  omega


private lemma noPartyMain (c : C) (hc : c ∈ party) :
    (main.filter fun i => c ∈ A i).card = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  rw [insideMain,unionSize,fs,card_empty,zero_mul]

private lemma pdue (c : C) (hc : c ∈ party) :
    ((univ \ main).filter fun i => c ∈ A i).card ≤ 466 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  apply le_trans _ (outsize j).le
  apply card_le_card
  intro i hi
  obtain ⟨out,app⟩ := mem_filter.mp hi
  obtain ⟨l,h⟩ := outside (mem_sdiff.mp out).2
  rw [external l i h,mem_singleton] at app
  rwa [soloInj app]

private lemma nonParty (c : C) (hc : c ∈ base ∪ cheap) :
    ((univ \ main).filter fun i => c ∈ A i).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨out,app⟩ := mem_filter.mp hi
  obtain ⟨l,h⟩ := outside (mem_sdiff.mp out).2
  rw [external l i h,mem_singleton] at app
  exact disjoint_left.mp splitTwo hc (mem_image.mpr ⟨l,mem_univ _,app.symm⟩)

private def chosen (k : ℕ) : Finset C :=
  (univ.filter fun d : Day => d.val < k).image ticket
private lemma length (k : ℕ) : (chosen k).card = min 351 k := by
  rw [chosen,card_image_of_injective _ tickInj,Fin.card_filter_val_lt]
private lemma growth : Monotone chosen := by
  intro i j h c hc
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
  exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2.trans_le h⟩,rfl⟩

private lemma outsideZero (v : Voter) (hv : v ∉ main) :
    (A v ∩ chosen 351).card = 0 := by
  obtain ⟨j,h⟩ := outside hv
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨app,inside⟩ := mem_inter.mp hc
  obtain ⟨d,_,rfl⟩ := mem_image.mp inside
  rw [external j v h,mem_singleton] at app
  exact never d j app

private lemma progress (a : Atom) (v : Voter) (hv : v ∈ block a) (k : ℕ) :
    (one a.val < k → 1 ≤ (A v ∩ chosen k).card) ∧
    (two a.val < k → 2 ≤ (A v ∩ chosen k).card) ∧
    (k = 351 → (A v ∩ chosen k).card = 3) := by
  obtain ⟨x,y,z,_⟩ := times a
  let i : Day := ⟨one a.val,x.trans (y.trans z)⟩
  let j : Day := ⟨two a.val,y.trans z⟩
  let l : Day := ⟨three a.val,z⟩
  have e₁ : ticket i ≠ ticket j := fun e => x.ne (congrArg Fin.val (tickInj e))
  have e₂ : ticket i ≠ ticket l := fun e => (x.trans y).ne (congrArg Fin.val (tickInj e))
  have e₃ : ticket j ≠ ticket l := fun e => y.ne (congrArg Fin.val (tickInj e))
  have take (d : Day) (h : tagged a d) (hd : d.val < k) : ticket d ∈ A v ∩ chosen k :=
    mem_inter.mpr ⟨(ap _ _ hv _).mpr ((ftick _ _).mpr h),
      mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩⟩
  have ai : tagged a i := Or.inl rfl
  have aj : tagged a j := Or.inr (Or.inl rfl)
  have al : tagged a l := Or.inr (Or.inr rfl)
  refine ⟨fun h => card_pos.mpr ⟨_,take i ai h⟩,?_,?_⟩
  · intro h
    have ss : {ticket i,ticket j} ⊆ A v ∩ chosen k :=
      insert_subset (take i ai (x.trans h)) (singleton_subset_iff.mpr (take j aj h))
    simpa only [card_pair e₁] using card_le_card ss
  intro h
  subst k
  have eq : A v ∩ chosen 351 = {ticket i,ticket j,ticket l} := by
    apply Subset.antisymm
    · intro c hc
      obtain ⟨app,inside⟩ := mem_inter.mp hc
      obtain ⟨d,_,rfl⟩ := mem_image.mp inside
      rcases (ftick a d).mp ((ap a v hv _).mp app) with e|e|e
      · rw [show d = i from Fin.ext e]; simp
      · rw [show d = j from Fin.ext e]; simp
      · rw [show d = l from Fin.ext e]; simp
    exact insert_subset (take i ai i.isLt) (insert_subset (take j aj j.isLt)
      (singleton_subset_iff.mpr (take l al l.isLt)))
  rw [eq,card_insert_of_notMem (by simp [e₁,e₂]),card_pair e₃]


private lemma steady (v : Voter) (hv : v ∈ main) :
    (A v ∩ chosen 351).card = 3 := by
  obtain ⟨a,ha⟩ := inMain.mp hv
  exact (progress a v ha _).2.2 rfl

private lemma fourAux (G : Finset Voter) (S : Finset Atom) (sz : S.card ≤ 4)
    (b : Atom → Finset Voter) (cap : ∀ a, (b a).card ≤ 175)
    (cover : ∀ v ∈ G, ∃ a : Atom, v ∈ b a ∧ a ∈ S) : G.card ≤ 700 := by
  have sub : G ⊆ S.biUnion b := by
    intro v hv
    obtain ⟨a,av,hs⟩ := cover v hv
    exact mem_biUnion.mpr ⟨a,hs,av⟩
  have k := (card_le_card sub).trans (card_biUnion_le_card_mul S b 175 (fun a _ => cap a))
  omega

private lemma four (G : Finset Voter) (j : Pt)
    (single : ∀ v ∈ G, ∃ a : Atom, v ∈ block a ∧ a.val/4 = j.val) :
    G.card ≤ 700 := by
  let S := univ.filter fun a : Atom => a.val/4 = j.val
  have size : S.card ≤ 4 := by
    have u := coverAtoms S {j} (fun a ha => ⟨j,mem_singleton_self _,(mem_filter.mp ha).2⟩)
    simpa only [card_singleton,mul_one] using u
  apply fourAux G S size block (fun a => (bsize a).le)
  intro v hv
  obtain ⟨a,hv',eq⟩ := single v hv
  exact ⟨a,hv',mem_filter.mpr ⟨mem_univ _,eq⟩⟩

private lemma checkMain (k r : ℕ) (hk : k ≤ 351) (hr : 1 ≤ r) (G : Finset Voter)
    (co : r*164032 ≤ G.card*k) (c : C) (app : ∀ v ∈ G, c ∈ A v) (hp : c ∈ base ∪ cheap) :
    ∃ v ∈ G, r ≤ (A v ∩ chosen k).card := by
  have active (v : Voter) (hv : v ∈ G) : v ∈ main := by
    by_contra no
    obtain ⟨j,h⟩ := outside no
    have b := app v hv
    rw [external j v h,mem_singleton] at b
    exact disjoint_left.mp splitTwo hp (mem_image.mpr ⟨j,mem_univ _,b.symm⟩)
  have sub : G ⊆ main.filter fun v => c ∈ A v :=
    fun v hv => mem_filter.mpr ⟨active v hv,app v hv⟩
  have cardcheap (hc : c ∈ cheap) : G.card ≤ 1225 :=
    (card_le_card sub).trans (cheapPrice c hc)
  have upper : G.card ≤ 1400 := by
    rcases mem_union.mp hp with h|h
    · exact (card_le_card sub).trans (basePrice c h)
    · exact (cardcheap h).trans (by decide)
  have bound := co.trans (Nat.mul_le_mul_right k upper)
  have top : r ≤ 2 := by omega
  have big : 0 < G.card := by
    have := Nat.mul_le_mul_left G.card hk
    omega
  obtain ⟨v,hv⟩ := card_pos.mp big
  by_contra! miss
  have empty (u : Voter) (hu : u ∈ G) (a : Atom) (ha : u ∈ block a) :
      ¬ early a ∧ (r = 1 → k ≤ one a.val) ∧ (r = 2 → k ≤ two a.val) := by
    obtain ⟨_,_,_,_,_,w,_⟩ := times a
    obtain ⟨x,y,_⟩ := progress a u ha k
    have b := miss u hu
    refine ⟨fun e => ?_,?_⟩
    · obtain ⟨p,q⟩ := w e
      omega
    omega
  by_cases hc : c ∈ cheap
  · have small := co.trans (Nat.mul_le_mul_right k (cardcheap hc))
    obtain ⟨a,ha⟩ := inMain.mp (active v hv)
    have bad := empty v hv a ha
    have t := times a
    have oneR : r = 1 := by omega
    have low : 134 ≤ k := by omega
    have tight : k = 134 := by omega
    have u : G.card ≤ 700 := by
      apply four G 215
      intro w hw
      obtain ⟨b,hb⟩ := inMain.mp (active w hw)
      exact ⟨b,hb,(times b).2.2.2.2.2.2 (low.trans ((empty w hw b hb).2.1 oneR))⟩
    have q := Nat.mul_le_mul_right k u
    omega
  have trace (u : Voter) (hu : u ∈ G) : ∃ a : Atom, u ∈ block a ∧
      ∃ j ∈ pairs c, a.val/4 = j.val ∧ 144 ≤ j.val ∧ j.val < 216 := by
    obtain ⟨a,ha⟩ := inMain.mp (active u hu)
    exact ⟨a,ha,slowLoc c hc a ((ap a u ha c).mp (app u hu)) (empty u hu a ha).1⟩
  obtain ⟨_,_,j,hj,_,p,q⟩ := trace v hv
  have u : G.card ≤ 700 := by
    apply four G j
    intro w hw
    obtain ⟨b,hb,i,hi,eq,l,m⟩ := trace w hw
    exact ⟨b,hb,eq.trans (congrArg Fin.val (uniqueSlow c hi hj l p m q))⟩
  have first : r = 1 := by
    have z := Nat.mul_le_mul_left G.card hk
    omega
  have lateK : 135 ≤ k := by
    have z := Nat.mul_le_mul_right k u
    omega
  obtain ⟨a,ha⟩ := inMain.mp (active v hv)
  have := (times a).2.2.2.1
  have h := (empty v hv a ha).2.1 first
  omega


private lemma reachable (k : ℕ) (hk : k ≤ 351) : is_ejr_committee A k (chosen k) := by
  refine ⟨(length k).trans (min_eq_right hk),?_⟩
  intro r hr G co
  obtain ⟨c,hc⟩ := card_pos.mp (hr.trans co.2)
  have app := (mem_filter.mp hc).2
  have hi : c ∈ (base ∪ cheap) ∪ party := by rw [total]; exact mem_univ c
  rcases mem_union.mp hi with h|h
  · exact checkMain k r hk hr G co.1 c app h
  have s : G ⊆ (univ \ main).filter (fun i => c ∈ A i) := by
    intro v hv
    have no : v ∉ main := by
      intro vm
      exact notMem_empty v (card_eq_zero.mp (noPartyMain c h) ▸ mem_filter.mpr ⟨vm,app v hv⟩)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,no⟩,app v hv⟩
  have bound : r*164032 ≤ 466*k :=
    co.1.trans (Nat.mul_le_mul_right k ((card_le_card s).trans (pdue c h)))
  omega

private lemma must (Z : Finset C) (good : is_ejr_committee A 352 Z) (j : Fin 2) :
    solo j ∈ Z := by
  have co : is_ejr_cohesive_group A 352 1 (voters j) := by
    constructor
    · rw [outsize]
    apply card_pos.mpr
    refine ⟨solo j,mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩⟩
    rw [external j i hi]
    exact mem_singleton_self _
  obtain ⟨v,hv,x⟩ := good.2 _ le_rfl _ co
  obtain ⟨c,hc⟩ := card_pos.mp x
  obtain ⟨app,h⟩ := mem_inter.mp hc
  rw [external j v hv,mem_singleton] at app
  rwa [← app]

private lemma better (U W : Finset C) (jr : is_ejr_committee A 134 U)
    (size : W.card = 351) (sub : U ⊆ W) :
    EJRHarm.score A W ≤ EJRHarm.score A (chosen 351) ∧
    (∀ Z, is_ejr_committee A 352 Z → W ⊆ Z →
      EJRHarm.score A W < EJRHarm.score A (chosen 351)) := by
  have cert := minimumCheap A f block bsize bdis ap enough cheap fsmall
    (coverCount f cheap tri pairs ps ploc psub) U W jr sub
  have p := price A main (chosen 351) steady outsideZero ms base cheap party
    basePrice cheapPrice noPartyMain pdue nonParty splitOne splitTwo total W size cert
  refine ⟨p.1,fun Z good subZ => p.2 ?_⟩
  by_contra h
  have dis : Disjoint W party := disjoint_left.mpr fun c cw cp => h ⟨c,mem_inter.mpr ⟨cw,cp⟩⟩
  have also : party ⊆ Z := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact must Z good j
  have large := card_le_card (union_subset subZ also)
  rw [card_union_of_disjoint dis,size,party,card_image_of_injective _ soloInj,card_univ,
    Fintype.card_fin,good.1] at large
  omega
end
end EJRTri


open Finset

theorem ejr_reachable_pav_stuck :
    ∃ (m : ℕ) (B : Fin 164032 → Finset (Fin m)) (P : ℕ → Finset (Fin m)),
      352 ≤ m ∧ Monotone P ∧ (∀ k ≤ 351, is_ejr_committee B k (P k)) ∧
      ∀ U W : Finset (Fin m), is_ejr_committee B 134 U → W.card = 351 → U ⊆ W →
        EJRHarm.score B W ≤ EJRHarm.score B (P 351) ∧
          (∀ Z, is_ejr_committee B 352 Z → W ⊆ Z →
            EJRHarm.score B W < EJRHarm.score B (P 351)) := by
  have b : 352 ≤ EJRTri.M := by
    have x := card_le_univ (insert (EJRTri.solo 0) (EJRTri.chosen 351))
    have no : EJRTri.solo 0 ∉ EJRTri.chosen 351 := by
      intro h
      obtain ⟨d,_,e⟩ := mem_image.mp h
      exact EJRTri.never d 0 e
    rw [card_insert_of_notMem no,EJRTri.length,Fintype.card_fin] at x
    exact x
  exact ⟨EJRTri.M,EJRTri.A,EJRTri.chosen,b,EJRTri.growth,EJRTri.reachable,EJRTri.better⟩
