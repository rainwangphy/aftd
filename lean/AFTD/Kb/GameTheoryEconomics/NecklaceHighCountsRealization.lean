import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# necklace_high_counts_realization

Topic: fair_division   Node: 9c4cdc0f9d46

Provenance: helper lemma. OP-3243, arXiv:2612.09956, Conjecture 1.2 and §6.2. Realization step for rounding two values per color.

Given a fractional assignment with nonnegative real entries, column sums one and the same nonnegative integer count q(c) of each color in each row, designate some beads high. Let a(i,c) be nonnegative integers having, for each color, the correct total number of highs. Suppose each differs from the corresponding high mass by strictly less than one, and for each color at most three rows differ at all. There is an assignment using only positive shares that gives every row exactly q(c) beads and a(i,c) highs of each color.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace NeckRealize
open Finset

variable {n k t : ℕ}

noncomputable def mass (color : Fin n → Fin k) (high : Fin n → Bool)
    (x : Fin t → Fin n → ℝ) (i : Fin t) (c : Fin k) : ℝ :=
  ∑ b ∈ univ.filter (fun b => color b = c ∧ high b = true), x i b

/-- In any cut of the changed rows, one side changes in at most one place. -/
lemma cut_lt (f : Fin t → ℝ) (zero : ∑ i, f i = 0)
    (near : ∀ i, |f i| < 1)
    (small : (univ.filter (fun i => f i ≠ 0)).card ≤ 3) (s : Finset (Fin t)) :
    |∑ i ∈ s, f i| < 1 := by
  classical
  have one (u : Finset (Fin t)) (h : u.card ≤ 1) : |∑ i ∈ u, f i| < 1 := by
    rcases u.eq_empty_or_nonempty with hu|⟨i,hi⟩
    · simp [hu]
    rw [sum_eq_single_of_mem i hi]
    · exact near i
    · intro j hj ne
      exact (ne (card_le_one_iff.mp h hj hi)).elim
  let D := univ.filter (fun i => f i ≠ 0)
  have sub : ∑ i ∈ D ∩ s, f i = ∑ i ∈ s, f i := by
    apply sum_subset inter_subset_right
    intro i hi hn
    by_contra h
    exact hn (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hi⟩)
  rw [← sub]
  by_cases h : (D ∩ s).card ≤ 1
  · exact one _ h
  have h' : (D \ s).card ≤ 1 := by
    have := card_inter_add_card_sdiff D s
    change D.card ≤ 3 at small
    omega
  have z : ∑ i ∈ D, f i = 0 := by
    unfold D
    rw [sum_filter_ne_zero, zero]
  have part := sum_inter_add_sum_sdiff D s f
  rw [z] at part
  rw [eq_neg_of_add_eq_zero_left part, abs_neg]
  exact one _ h'

variable {L : Type} [Fintype L] [DecidableEq L]

abbrev Slots (d : Fin t → L → ℕ) :=
  Σ p : L × Fin t, Fin (d p.2 p.1)

lemma slot_card {d : Fin t → L → ℕ} (S : Finset (Slots d)) :
    S.card = ∑ l : L, ∑ i : Fin t, ∑ r : Fin (d i l),
      if ((⟨(l,i),r⟩ : Slots d) ∈ S) then 1 else 0 := by
  calc
    _ = ∑ z : Slots d, if z ∈ S then 1 else 0 := by simp
    _ = _ := by simp only [Slots, Fintype.sum_sigma, Fintype.sum_prod_type]

lemma slot_count (d : Fin t → L → ℕ) (l : L) (i : Fin t) :
    (∑ z : Slots d, if z.1 = (l,i) then (1 : ℕ) else 0) = d i l := by
  simp only [Slots, Fintype.sum_sigma]
  simp [apply_ite Finset.card]

/-- Realize row demands separately for every tag by matching beads to slots. -/
lemma assign (tag : Fin n → L) (x : Fin t → Fin n → ℝ)
    (hx : ∀ i b, 0 ≤ x i b) (hc : ∀ b, ∑ i, x i b = 1)
    (d : Fin t → L → ℕ)
    (tot : ∀ l, (∑ i, (d i l : ℝ)) =
      ∑ i, ∑ b ∈ univ.filter (fun b => tag b = l), x i b)
    (bound : ∀ l (s : Finset (Fin t)),
      (∑ i ∈ s, ∑ b ∈ univ.filter (fun b => tag b = l), x i b) <
      (∑ i ∈ s, (d i l : ℝ)) + 1) :
    ∃ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) ∧
      ∀ i l, ((bundle_of σ i).filter (fun b => tag b = l)).card = d i l := by
  classical
  let A (b : Fin n) := (univ : Finset (Slots d)).filter fun z =>
    tag b = z.1.1 ∧ 0 < x z.1.2 b
  have count (S : Finset (Fin n)) :
      S.card = ∑ l, (S.filter (fun b => tag b = l)).card := by
    symm
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion A).card := by
    rw [count S, slot_card]
    refine sum_le_sum fun l _ => ?_
    let U := S.filter (fun b => tag b = l)
    let R := univ.filter (fun i : Fin t => ∃ b ∈ U, 0 < x i b)
    have hreal : (U.card : ℝ) < (∑ i ∈ R, (d i l : ℝ)) + 1 := by
      apply lt_of_le_of_lt _ (bound l R)
      calc
        _ = ∑ b ∈ U, ∑ i, x i b := by simp [hc]
        _ = ∑ i ∈ R, ∑ b ∈ U, x i b := by
          rw [sum_comm]
          symm
          apply sum_subset (subset_univ _)
          intro i _ hn
          refine sum_eq_zero fun b hb => ?_
          exact le_antisymm (le_of_not_gt (fun p =>
            hn (mem_filter.mpr ⟨mem_univ _, b, hb, p⟩))) (hx i b)
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => hx i b)
          intro b hb
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
    have hnat : U.card ≤ ∑ i ∈ R, d i l :=
      Nat.lt_succ_iff.mp (by exact_mod_cast hreal)
    apply hnat.trans
    rw [show R = univ.filter (fun i : Fin t => ∃ b ∈ U, 0 < x i b) from rfl,
      sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases h : ∃ b ∈ U, 0 < x i b
    · rw [if_pos h]
      obtain ⟨b, hb, hp⟩ := h
      have allS (r : Fin (d i l)) : (⟨(l,i),r⟩ : Slots d) ∈ S.biUnion A := by
        obtain ⟨hs,hl⟩ := mem_filter.mp hb
        exact mem_biUnion.mpr ⟨b, hs, mem_filter.mpr ⟨mem_univ _, hl, hp⟩⟩
      simp only [allS, if_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, le_refl]
    · rw [if_neg h]
      exact Nat.zero_le _
  obtain ⟨g, hg, hs⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp hall
  have size : Fintype.card (Fin n) = Fintype.card (Slots d) := by
    rw [← card_univ, ← card_univ, count, slot_card]
    simp only [mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    refine sum_congr rfl fun l _ => ?_
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, tot, sum_comm]
    simp [hc]
  let e : Fin n ≃ Slots d := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,size⟩)
  have he (b) : tag b = (e b).1.1 ∧ 0 < x (e b).1.2 b :=
    (mem_filter.mp (hs b)).2
  let σ : Fin n → Fin t := fun b => (e b).1.2
  refine ⟨σ, fun b => (he b).2, ?_⟩
  intro i l
  calc
    _ = ∑ b : Fin n, if (e b).1 = (l,i) then (1 : ℕ) else 0 := by
      simp [bundle_of, filter_filter, σ, fun b => (he b).1, Prod.ext_iff, and_comm]
    _ = ∑ z : Slots d, if z.1 = (l,i) then (1 : ℕ) else 0 :=
      Equiv.sum_comp e (fun z => if z.1 = (l,i) then (1 : ℕ) else 0)
    _ = d i l := slot_count _ _ _

end NeckRealize

open Finset NeckRealize in
theorem necklace_high_counts_realization {n k t : ℕ} (color : Fin n → Fin k) (high : Fin n → Bool)
    (q : Fin k → ℕ) (x : Fin t → Fin n → ℝ)
    (hx : ∀ i b, 0 ≤ x i b) (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (a : Fin t → Fin k → ℕ)
    (tot : ∀ c, ∑ i, (a i c : ℝ) = ∑ i, mass color high x i c)
    (near : ∀ i c, |(a i c : ℝ) - mass color high x i c| < 1)
    (small : ∀ c, (univ.filter (fun i =>
      (a i c : ℝ) ≠ mass color high x i c)).card ≤ 3) :
    ∃ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i c, ((bundle_of σ i).filter (fun b => color b = c ∧ high b = true)).card =
        a i c := by
  classical
  let tag (b : Fin n) := (color b, high b)
  let d (i : Fin t) (l : Fin k × Bool) := if l.2 then a i l.1 else q l.1 - a i l.1
  have aq (i c) : a i c ≤ q c := by
    have hle : mass color high x i c ≤ (q c : ℝ) := by
      rw [← hq i c]
      apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => hx i b)
      intro b hb
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.1⟩
    have lt : (a i c : ℝ) < (q c : ℝ) + 1 := by
      linarith only [hle, (abs_lt.mp (near i c)).2]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast lt)
  let err (i : Fin t) (c : Fin k) := (a i c : ℝ) - mass color high x i c
  have sum0 (c) : ∑ i, err i c = 0 := by
    simp only [err, sum_sub_distrib, tot, sub_self]
  have cuts (c) (s : Finset (Fin t)) : |∑ i ∈ s, err i c| < 1 := by
    apply cut_lt _ (sum0 c) (fun i => near i c)
    simpa only [err, sub_ne_zero] using small c
  let diff (i : Fin t) (l : Fin k × Bool) := (d i l : ℝ) -
    ∑ b ∈ univ.filter (fun b => tag b = l), x i b
  have diff_eq (i c u) : diff i (c,u) = if u then err i c else -err i c := by
    have part := sum_filter_add_sum_filter_not
      (univ.filter (fun b => color b = c)) (fun b => high b = true) (x i)
    rw [hq i c, filter_filter, filter_filter] at part
    cases u
    · simp only [diff, d, tag, Bool.false_eq_true, if_false, Nat.cast_sub (aq i c),
        Prod.mk.injEq, err, mass]
      simp only [Bool.not_eq_true] at part
      linarith only [part]
    · simp [diff, d, err, tag, mass]
  have full (l : Fin k × Bool) : (∑ i, (d i l : ℝ)) =
      ∑ i, ∑ b ∈ univ.filter (fun b => tag b = l), x i b := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    change ∑ i, diff i l = 0
    obtain ⟨c,u⟩ := l
    cases u <;> simp [diff_eq, sum_neg_distrib, sum0]
  have bound (l : Fin k × Bool) (s : Finset (Fin t)) :
      (∑ i ∈ s, ∑ b ∈ univ.filter (fun b => tag b = l), x i b) <
      (∑ i ∈ s, (d i l : ℝ)) + 1 := by
    have p : |∑ i ∈ s, diff i l| < 1 := by
      obtain ⟨c,u⟩ := l
      cases u <;> simpa [diff_eq, sum_neg_distrib] using cuts c s
    unfold diff at p
    rw [sum_sub_distrib] at p
    linarith only [(abs_lt.mp p).1]
  obtain ⟨σ,hs,hd⟩ := assign tag x hx hc d full bound
  have good (i c) :
      ((bundle_of σ i).filter (fun b => color b = c ∧ high b = true)).card = a i c := by
    simpa [tag,d] using hd i (c,true)
  refine ⟨σ,hs,?_,good⟩
  intro i c
  have low :
      ((bundle_of σ i).filter (fun b => color b = c ∧ high b = false)).card =
        q c - a i c := by
    simpa [tag,d] using hd i (c,false)
  have part := card_filter_add_card_filter_not
    (s := (bundle_of σ i).filter (fun b => color b = c)) (fun b => high b = true)
  simp only [filter_filter, Bool.not_eq_true, good, low] at part
  have := aq i c
  omega
