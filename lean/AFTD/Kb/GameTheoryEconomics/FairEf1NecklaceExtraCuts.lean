import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.NecklaceFairRoundingDiscrepancy
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# fair_ef1_necklace_extra_cuts

Topic: fair_division   Node: e0c2a28b4b55

Provenance: original. Related work: OP-3243, arXiv:2612.09956 §6.2 Question 6.1. The continuous division theorem for additive measures supplies the input outside Lean. Discrepancy and restoration arguments are new here.

For natural numbers n,k and t with 2 ≤ t, take n ordered beads colored with k colors and a nonnegative real value v for each bead. Suppose every color count is a multiple of t. Assume NeckRepair.ContinuousInput for this color map, t, and B=(t−1)(k+1). In detail, for every subset A with its color counts divisible by t, and every nonnegative weight on the full necklace, there must be a nonnegative fractional matrix with t rows and n columns, each column summing to one. Within A, each recipient gets exactly one t-th of each color and equal total weighted share. Every full assignment using positive entries of that matrix has at most B cuts. Then there exists an assignment on all n beads with at most B + 48 times t cubed transitions that is fair for every color and EF1 for v.
-/

namespace NeckRepair
open Finset

def Wide {n k : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (A : Finset (Fin n)) (w : ℝ) : Prop :=
  ∀ b ∈ A, ∀ c ∈ A, color b = color c → v b - v c ≤ w

def Counts {n k : ℕ} (t : ℕ) (color : Fin n → Fin k) (A : Finset (Fin n)) :=
  ∀ c, t ∣ (A.filter (fun b => color b = c)).card

/-- Including zero in the set of candidates also handles the empty necklace. -/
lemma width {n k : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (A : Finset (Fin n)) :
    ∃ w, 0 ≤ w ∧ Wide color v A w ∧
      (∀ z, 0 ≤ z → Wide color v A z → w ≤ z) ∧
      (0 < w → ∃ b ∈ A, ∃ c ∈ A, color b = color c ∧ v b - v c = w) := by
  classical
  let P := (A ×ˢ A).filter fun p => color p.1 = color p.2
  let D := P.image fun p => v p.1 - v p.2
  obtain ⟨w,hw,best⟩ := exists_max_image (insert (0 : ℝ) D) id
    ⟨0,mem_insert_self _ _⟩
  have h0 : 0 ≤ w := best 0 (mem_insert_self _ _)
  have attained (hp : 0 < w) :
      ∃ b ∈ A, ∃ c ∈ A, color b = color c ∧ v b - v c = w := by
    have hd : w ∈ D := (mem_insert.mp hw).resolve_left hp.ne'
    obtain ⟨⟨b,c⟩,hm,he⟩ := mem_image.mp hd
    obtain ⟨hab,hbc⟩ := mem_filter.mp hm
    exact ⟨b,(mem_product.mp hab).1,c,(mem_product.mp hab).2,hbc,he⟩
  refine ⟨w,h0,?_,?_,attained⟩
  · intro b hb c hc he
    apply best (v b - v c)
    exact mem_insert.mpr (Or.inr (mem_image.mpr
      ⟨(b,c),mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,he⟩,rfl⟩))
  · intro z hz hz'
    rcases h0.eq_or_lt with e | h
    · exact e.symm.le.trans hz
    obtain ⟨b,hb,c,hc,he,rfl⟩ := attained h
    exact hz' b hb c hc he

/-- Extend the two witnesses to a full group of the same color. -/
lemma pick {n k t : ℕ} {color : Fin n → Fin k} {A : Finset (Fin n)}
    (ht : 2 ≤ t) (hA : Counts t color A) (v : Fin n → ℝ)
    {b c : Fin n} (hb : b ∈ A) (hc : c ∈ A)
    (hbc : color b = color c) (hpos : 0 < v b - v c) :
    ∃ G : Finset (Fin n), G ⊆ A ∧ G.card = t ∧
      (∀ g ∈ G, color g = color b) ∧ b ∈ G ∧ c ∈ G ∧ Counts t color (A \ G) := by
  let B := A.filter fun x => color x = color b
  have hbB : b ∈ B := mem_filter.mpr ⟨hb,rfl⟩
  have hcB : c ∈ B := mem_filter.mpr ⟨hc,hbc.symm⟩
  have hsub : ({b,c} : Finset (Fin n)) ⊆ B := by
    intro g hg
    rcases mem_insert.mp hg with e | e
    · exact e.symm ▸ hbB
    · exact (mem_singleton.mp e).symm ▸ hcB
  have ne : b ≠ c := fun e => (sub_pos.mp hpos).ne (congrArg v e.symm)
  have small : ({b,c} : Finset (Fin n)).card ≤ t := by simpa [ne] using ht
  have large : t ≤ B.card :=
    Nat.le_of_dvd (card_pos.mpr ⟨b,hbB⟩) (hA (color b))
  obtain ⟨G,inc,sub,size⟩ := exists_subsuperset_card_eq hsub small large
  have hue : ∀ g ∈ G, color g = color b :=
    fun g hg => (mem_filter.mp (sub hg)).2
  refine ⟨G,fun _ hg => (mem_filter.mp (sub hg)).1,size,hue,
    inc (by simp),inc (by simp),?_⟩
  intro d
  by_cases he : d = color b
  · subst d
    have e : (A \ G).filter (fun x => color x = color b) = B \ G := by
      ext x
      simp only [B,mem_filter,mem_sdiff]
      exact and_right_comm
    rw [e, card_sdiff_of_subset sub, size]
    exact Nat.dvd_sub (hA (color b)) (dvd_refl t)
  · have e : (A \ G).filter (fun x => color x = d) = A.filter (fun x => color x = d) := by
      ext x
      simp only [mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,fun hx => he (h.2.symm.trans (hue x hx))⟩,h.2⟩⟩
    rw [e]
    exact hA d

/-- Sort the loads and negated bead values in increasing order, then pair
the two lists by rank. Ties in either order are unrestricted. -/
lemma reverse {n t : ℕ} (x : Fin t → ℝ) (v : Fin n → ℝ)
    {G : Finset (Fin n)} (hG : G.card = t) :
    ∃ f : Fin t ≃ ↥G, ∀ i j, x i < x j → v (f j) ≤ v (f i) := by
  let e : Fin t ≃ ↥G := (Finset.equivFinOfCardEq hG).symm
  let y : Fin t → ℝ := fun r => -v (e r)
  refine ⟨(Tuple.sort x).symm.trans ((Tuple.sort y).trans e),?_⟩
  intro i j hij
  have order : (Tuple.sort x).symm i ≤ (Tuple.sort x).symm j := by
    by_contra! h
    have h' := Tuple.monotone_sort x h.le
    exact hij.not_ge (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h')
  apply neg_le_neg_iff.mp
  exact Tuple.monotone_sort y order

end NeckRepair






namespace NeckRepair
open Finset

def part {n t : ℕ} (A : Finset (Fin n)) (σ : Fin n → Fin t) (i : Fin t) :=
  A.filter fun b => σ b = i

noncomputable def load {n t : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n))
    (σ : Fin n → Fin t) (i : Fin t) := ∑ b ∈ part A σ i, v b

def Fair {n t k : ℕ} (color : Fin n → Fin k) (A : Finset (Fin n)) (σ : Fin n → Fin t) :=
  ∀ i j c, ((part A σ i).filter (fun b => color b = c)).card =
    ((part A σ j).filter (fun b => color b = c)).card

/-- Every new cut lies immediately before or after a bead in the changed set. -/
private lemma cuts_change {n t : ℕ} (G : Finset (Fin n)) (σ τ : Fin n → Fin t)
    (heq : ∀ b ∉ G, τ b = σ b) :
    open_necklace_cuts τ ≤ open_necklace_cuts σ + 2 * G.card := by
  let prev (b : Fin n) : Fin n := ⟨b.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  let cuts (ρ : Fin n → Fin t) := univ.filter fun i : Fin n =>
    if h : i.val + 1 < n then ρ i ≠ ρ ⟨i.val + 1, h⟩ else false
  have hsub : cuts τ ⊆ cuts σ ∪ (G ∪ G.image prev) := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    simp only [mem_union]
    by_cases hiG : i ∈ G
    · exact Or.inr (Or.inl hiG)
    by_cases h : i.val + 1 < n
    · rw [dif_pos h] at hne
      by_cases hj : (⟨i.val + 1, h⟩ : Fin n) ∈ G
      · refine Or.inr (Or.inr (mem_image.mpr ⟨_, hj, ?_⟩))
        exact Fin.ext (Nat.add_sub_cancel i.val 1)
      · refine Or.inl (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [dif_pos h]
        rw [heq i hiG, heq _ hj] at hne
        exact hne
    · simp [h] at hne
  change (cuts τ).card ≤ (cuts σ).card + 2 * G.card
  have hp : (G.image prev).card ≤ G.card := card_image_le
  calc
    _ ≤ (cuts σ ∪ (G ∪ G.image prev)).card := card_le_card hsub
    _ ≤ (cuts σ).card + (G ∪ G.image prev).card := card_union_le _ _
    _ ≤ _ := by
      have hu := card_union_le G (G.image prev)
      omega

/-- Restore a monochromatic group by giving every recipient its prescribed bead. -/
lemma restore {n t k : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (A G : Finset (Fin n)) (c : Fin k) (f : Fin t ≃ ↥G) (σ : Fin n → Fin t)
    (hGA : G ⊆ A) (hmono : ∀ g ∈ G, color g = c) (hfair : Fair color (A \ G) σ) :
    ∃ τ : Fin n → Fin t, Fair color A τ ∧
      open_necklace_cuts τ ≤ open_necklace_cuts σ + 2 * t ∧
      ∀ i, part A τ i = insert (f i).val (part (A \ G) σ i) ∧
        load v A τ i = load v (A \ G) σ i + v (f i) := by
  let τ (b : Fin n) := if hb : b ∈ G then f.symm ⟨b, hb⟩ else σ b
  have heq (b : Fin n) (hb : b ∉ G) : τ b = σ b := dif_neg hb
  have hrep (i : Fin t) : τ (f i).val = i := by
    unfold τ
    rw [dif_pos (f i).property]
    exact f.symm_apply_apply i
  have hnew (i : Fin t) : part A τ i = insert (f i).val (part (A \ G) σ i) := by
    ext b
    simp only [part, mem_filter, mem_insert, mem_sdiff]
    by_cases hb : b ∈ G
    · constructor
      · rintro ⟨_, hit⟩
        left
        have hi : f.symm (⟨b, hb⟩ : ↥G) = i := by
          simpa only [τ, dif_pos hb] using hit
        rw [← hi, f.apply_symm_apply]
      · rintro (hbi | ⟨⟨_, hn⟩, _⟩)
        · rw [hbi]
          exact ⟨hGA (f i).property, hrep i⟩
        · exact (hn hb).elim
    · have hne : b ≠ (f i).val := by
        intro hbi
        apply hb
        rw [hbi]
        exact (f i).property
      simp [hb, hne, heq b hb]
  have hnot (i : Fin t) : (f i).val ∉ part (A \ G) σ i :=
    fun hi => (mem_sdiff.mp (mem_filter.mp hi).1).2 (f i).property
  have hmore (i : Fin t) (d : Fin k) :
      ((part A τ i).filter (fun b => color b = d)).card =
      ((part (A \ G) σ i).filter (fun b => color b = d)).card +
        (if c = d then 1 else 0) := by
    have hn : (f i).val ∉ (part (A \ G) σ i).filter (fun b => color b = d) :=
      fun h => hnot i (mem_filter.mp h).1
    rw [hnew i, filter_insert, hmono _ (f i).property]
    by_cases hd : c = d
    · simp only [if_pos hd, card_insert_of_notMem hn]
    · simp only [if_neg hd, Nat.add_zero]
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro i j d
    rw [hmore i d, hmore j d, hfair i j d]
  · have hg : G.card = t := by simpa using (Fintype.card_congr f).symm
    simpa only [hg] using cuts_change G σ τ heq
  · intro i
    refine ⟨hnew i, ?_⟩
    unfold load
    rw [hnew i, sum_insert (hnot i), add_comm]

end NeckRepair


namespace NeckRepair
open Finset
noncomputable section

def fee (w C d : ℝ) : ℝ := if C < d then 1 + d / w else 0

lemma fee_nonneg {w C : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (d : ℝ) : 0 ≤ fee w C d := by
  unfold fee
  split
  · next h => exact add_nonneg zero_le_one (div_nonneg (hC.trans h.le) hw.le)
  · exact le_rfl

lemma relax {w W C : ℝ} (hw : 0 < w) (h : w ≤ W) (hC : 0 ≤ C) (d : ℝ) :
    fee W C d ≤ fee w C d := by
  unfold fee
  split
  · next e => exact add_le_add_right (div_le_div_of_nonneg_left (hC.trans e.le) hw h) _
  · exact le_rfl

lemma save {w C d e : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (h : e ≤ d ∨ e ≤ C) : fee w C e ≤ fee w C d := by
  by_cases g : C < e
  · have l := h.resolve_right (not_le_of_gt g)
    simp only [fee, if_pos g, if_pos (g.trans_le l)]
    exact add_le_add_right (div_le_div_of_nonneg_right l hw.le) _
  · rw [fee,if_neg g]
    exact fee_nonneg hw hC d

lemma drop_half {w C d e : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hd : C < d) (he : e ≤ d - w / 2) : fee w C e + 1/2 ≤ fee w C d := by
  rw [fee,fee,if_pos hd]
  split
  · have h : 1/2 ≤ d/w - e/w := by
      rw [← sub_div]
      exact (le_div_iff₀ hw).mpr (by linarith)
    linarith
  · linarith [div_nonneg (hC.trans hd.le) hw.le]

lemma cost_two {w C d e : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (h : e ≤ d ∨ e ≤ w) : fee w C e ≤ fee w C d + 2 := by
  rcases h with h|h
  · linarith [save (d := d) (e := e) hw hC (Or.inl h)]
  · have h2 : fee w C e ≤ 2 := by
      unfold fee
      split
      · linarith [(div_le_one hw).mpr h]
      · norm_num
    linarith [fee_nonneg hw hC d]

variable {t : ℕ}
def above (w C : ℝ) (x : Fin t → ℝ) (j : Fin t) := ∑ b, fee w C (x j - x b)
def below (w C : ℝ) (x : Fin t → ℝ) (i : Fin t) := ∑ b, fee w (max C (w/2)) (x b - x i)
def energy (w C : ℝ) (x : Fin t → ℝ) (i j : Fin t) :=
  5 * above w C x j + below w C x i

lemma summing (f g : Fin t → ℝ) (b : Fin t)
    (h : ∀ r, f r ≤ g r) (hb : f b + 1/2 ≤ g b) : ∑ r, f r + 1/2 ≤ ∑ r, g r := by
  have he := sum_le_sum (s := univ.erase b) (f := f) (g := g) (fun r _ => h r)
  rw [← add_sum_erase _ f (mem_univ b),← add_sum_erase _ g (mem_univ b)]
  linarith

lemma energy_nonneg {w C : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (x : Fin t → ℝ) (i j : Fin t) : 0 ≤ energy w C x i j :=
  add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => fee_nonneg hw hC _))
    (sum_nonneg fun _ _ => fee_nonneg hw (le_max_of_le_left hC) _)

lemma energy_mono {w W C : ℝ} (hw : 0 < w) (h : w ≤ W) (hC : 0 ≤ C)
    (x : Fin t → ℝ) (i j : Fin t) : energy W C x i j ≤ energy w C x i j :=
  add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => relax hw h hC _) (by positivity))
    (sum_le_sum fun b _ => by
      let d := x b - x i
      change fee W (max C (W/2)) d ≤ fee w (max C (w/2)) d
      by_cases e : max C (W/2) < d
      · have e' : max C (w/2) < d := (max_le_max le_rfl (by linarith : w/2 ≤ W/2)).trans_lt e
        simp only [fee, if_pos e, if_pos e']
        exact add_le_add_right (div_le_div_of_nonneg_left ((le_max_of_le_left hC).trans e.le) hw h) _
      · rw [fee, if_neg e]
        exact fee_nonneg hw (le_max_of_le_left hC) _)


lemma from_ahead {x a : Fin t → ℝ} (rev : ∀ i j, x i < x j → a j ≤ a i)
    (i j : Fin t) {C : ℝ} (hj : a j ≤ C) (hi : 0 ≤ a i)
    (he : C < (x j + a j) - (x i + a i)) : C < x j - x i ∧ a j ≤ a i := by
  have l : x i < x j := by linarith
  exact ⟨by linarith [rev i j l], rev i j l⟩

lemma energy_step {x a : Fin t → ℝ} (ha : ∀ i, 0 ≤ a i)
    (rev : ∀ i j, x i < x j → a j ≤ a i)
    (b c : Fin t) (hbig : ∀ r, a r ≤ a b) (hsmall : ∀ r, a c ≤ a r)
    (i j : Fin t) {C w : ℝ} (hw : 0 < w) (wid : a b - a c = w)
    (hj : a j ≤ C) (he : C < (x j + a j) - (x i + a i)) :
    energy w C (x+a) i j + 1/2 ≤ energy w C x i j := by
  have hC := (ha j).trans hj
  obtain ⟨hd,ji⟩ := from_ahead rev i j hj (ha i) he
  have A (p) : fee w C ((x+a) j - (x+a) p) ≤ fee w C (x j - x p) := by
    apply save hw hC
    simp only [Pi.add_apply]
    rcases lt_or_ge (x p) (x j) with l|l
    · exact Or.inl (by linarith [rev p j l])
    · exact Or.inr (by linarith [ha p])
  have B (p) : (x+a) p - (x+a) i ≤ x p - x i ∨ (x+a) p - (x+a) i ≤ a b - a i := by
    simp only [Pi.add_apply]
    rcases lt_or_ge (x i) (x p) with l|l
    · exact Or.inl (by linarith [rev i p l])
    · exact Or.inr (by linarith [hbig p])
  unfold energy
  by_cases high : w/2 ≤ a b - a j
  · obtain ⟨z, hz, hz'⟩ : ∃ z, x z ≤ x i ∧ a b ≤ a z := by
      rcases le_or_gt (x b) (x i) with l|l
      · exact ⟨b,l,le_rfl⟩
      · exact ⟨i,le_rfl,rev i b l⟩
    have gain : above w C (x+a) j + 1/2 ≤ above w C x j := by
      apply summing _ _ z A
      apply drop_half hw hC (by linarith)
      simp only [Pi.add_apply]; linarith
    have swap (p : Fin t) :
        4 * fee w C ((x+a) j - (x+a) p) + fee w (max C (w/2)) ((x+a) p - (x+a) i) ≤
        4 * fee w C (x j - x p) + fee w (max C (w/2)) (x p - x i) := by
      have g := A p
      have hM : 0 ≤ max C (w/2) := le_max_of_le_left hC
      rcases le_or_gt ((x+a) p - (x+a) i) (max C (w/2)) with e|e
      · linarith [save (d := x p - x i) hw hM (Or.inr e)]
      rcases lt_or_ge (x i) (x p) with l|l
      · have u : (x+a) p - (x+a) i ≤ x p - x i := by
          simp only [Pi.add_apply]; linarith [rev i p l]
        linarith [save hw hM (Or.inl u)]
      have f : x j - x p > C := by linarith
      have u : (x+a) j - (x+a) p ≤ x j - x p - w/2 := by
        simp only [Pi.add_apply] at e ⊢
        linarith [le_max_right C (w/2)]
      have h2 := cost_two (C := max C (w/2)) hw hM ((B p).imp_right fun h => by
        linarith [hsmall i])
      linarith [drop_half hw hC f u]
    have all := sum_le_sum (s := univ) (fun p _ => swap p)
    simp only [sum_add_distrib, ← mul_sum] at all
    unfold above below at *
    linarith
  · have u : a b - a i ≤ C := by linarith [ha c]
    obtain ⟨z, hz, hz'⟩ : ∃ z, x j ≤ x z ∧ a z ≤ a c := by
      rcases le_or_gt (x j) (x c) with l|l
      · exact ⟨c,l,le_rfl⟩
      · exact ⟨j,le_rfl,rev c j l⟩
    have gain : below w C (x+a) i + 1/2 ≤ below w C x i := by
      have m : max C (w/2) = C := max_eq_left (by linarith [ha c])
      unfold below
      rw [m]
      apply summing _ _ z
      · intro p
        exact save hw hC ((B p).imp_right fun e => e.trans u)
      · apply drop_half hw hC (by linarith)
        simp only [Pi.add_apply]; linarith
    have le : above w C (x+a) j ≤ above w C x j := sum_le_sum fun p _ => A p
    linarith


lemma energy_initial {w C : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (ht : 2 ≤ t) (x : Fin t → ℝ) (i j : Fin t)
    (d : ∀ r s, |x r - x s| ≤ 2 * ((t-1:ℕ):ℝ) * w) :
    energy w C x i j ≤ 12*(t:ℝ)^2 - 6*t := by
  have h (D : ℝ) (r s : Fin t) : fee w D (x r - x s) ≤ 2*(t:ℝ)-1 := by
    have g := (le_abs_self _).trans (d r s)
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at g
    unfold fee
    split
    · linarith [(div_le_iff₀ hw).mpr g]
    · have : (2 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
  have u : above w C x j ≤ (t:ℝ) * (2*(t:ℝ)-1) := by
    simpa [above,mul_sub] using sum_le_sum (s := univ) (fun r _ => h C j r)
  have z : below w C x i ≤ (t:ℝ) * (2*(t:ℝ)-1) := by
    simpa [below,mul_sub] using sum_le_sum (s := univ) (fun r _ => h (max C (w/2)) r i)
  unfold energy
  linarith

end
end NeckRepair


namespace NeckRepair
open Finset

def Approx {n k : ℕ} (t B : ℕ) (color : Fin n → Fin k) (v : Fin n → ℝ) :=
  ∀ (A : Finset (Fin n)), Counts t color A → ∀ w : ℝ, 0 ≤ w → Wide color v A w →
    ∃ σ : Fin n → Fin t, Fair color A σ ∧ open_necklace_cuts σ ≤ B ∧
      ∀ i j, |load v A σ i - load v A σ j| ≤ 2 * ((t-1:ℕ):ℝ) * w

lemma repair {n k t B : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (ht : 2 ≤ t) (hv : ∀ r, 0 ≤ v r) (H : Approx t B color v) (L : ℕ)
    (A : Finset (Fin n)) (hA : Counts t color A) :
    ∃ σ : Fin n → Fin t, Fair color A σ ∧ open_necklace_cuts σ ≤ B + L*(2*t) ∧
      ∀ i j C, 0 ≤ C → (∀ b ∈ part A σ j, v b ≤ C) →
        C < load v A σ j - load v A σ i →
        ∀ W, 0 < W → Wide color v A W →
          energy W C (load v A σ) i j + (L:ℝ)/2 ≤ 12*(t:ℝ)^2 - 6*t := by
  induction L generalizing A with
  | zero =>
    obtain ⟨w,hw,range,least,_⟩ := width color v A
    obtain ⟨σ,fair,cut,d⟩ := H A hA w hw range
    refine ⟨σ,fair,by simpa using cut,?_⟩
    intro i j C hC _ _ W hW r
    have bound (i j) := (d i j).trans (mul_le_mul_of_nonneg_left (least W hW.le r)
      (by positivity : (0:ℝ) ≤ 2 * ((t-1:ℕ):ℝ)))
    simpa using energy_initial hW hC ht (load v A σ) i j bound
  | succ L ih =>
    obtain ⟨w,hw,range,least,get⟩ := width color v A
    rcases hw.eq_or_lt with zero|pos
    · obtain ⟨σ,fair,cut,d⟩ := H A hA w hw range
      refine ⟨σ,fair,cut.trans (Nat.le_add_right _ _),?_⟩
      intro i j C hC _ he
      have e := (le_abs_self _).trans (d j i)
      rw [← zero, mul_zero] at e
      exact (he.not_ge (e.trans hC)).elim
    obtain ⟨b,hb,c,hc,bc,eq⟩ := get pos
    obtain ⟨G,hsub,hcard,mono,bG,cG,cnt⟩ :=
      pick ht hA v hb hc bc (eq.symm ▸ pos)
    obtain ⟨σ,fair,cut,old⟩ := ih (A \ G) cnt
    let x := load v (A \ G) σ
    obtain ⟨f,rev⟩ := reverse x v hcard
    let a (r : Fin t) := v (f r)
    obtain ⟨τ,full,cuts,ext⟩ := restore color v A G (color b) f σ hsub mono fair
    have loads : load v A τ = x + a := funext fun r => (ext r).2
    refine ⟨τ,full,?_,?_⟩
    · rw [Nat.succ_mul, ← Nat.add_assoc]
      exact cuts.trans (Nat.add_le_add_right cut _)
    intro i j C hC hmax he W hW r
    rw [loads] at he ⊢
    simp only [Pi.add_apply] at he
    rw [(ext j).1] at hmax
    have hj : a j ≤ C := hmax _ (mem_insert_self _ _)
    have bad : C < x j - x i := (from_ahead (a := a) rev i j hj (hv _) he).1
    have prev := old i j C hC (fun g hg => hmax _ (mem_insert_of_mem hg)) bad w pos
      (fun g hg d hd => range g (mem_sdiff.mp hg).1 d (mem_sdiff.mp hd).1)
    let p := f.symm ⟨b,bG⟩
    let q := f.symm ⟨c,cG⟩
    have pe : a p = v b := by simp [a,p]
    have qe : a q = v c := by simp [a,q]
    have hbig (s : Fin t) : a s ≤ a p := by
      have h := range (f s) (hsub (f s).property) c hc ((mono _ (f s).property).trans bc)
      rw [pe]
      unfold a
      linarith
    have hsmall (s : Fin t) : a q ≤ a s := by
      have h := range b hb (f s) (hsub (f s).property) (mono _ (f s).property).symm
      rw [qe]
      unfold a
      linarith
    have step := energy_step (x := x) (a := a) (fun s => hv _) rev p q hbig hsmall i j pos
      (by rw [pe,qe,eq]) hj he
    have liftW := energy_mono pos (least W hW.le r) hC (x+a) i j
    change energy w C x i j + (L:ℝ)/2 ≤ _ at prev
    rw [Nat.cast_succ]
    linarith only [prev,step,liftW]

end NeckRepair

open NeckRepair Finset in
lemma necklace_ef1_repair {n k t B : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (ht : 2 ≤ t) (hv : ∀ r, 0 ≤ v r)
    (hc : ∀ c, t ∣ (Finset.univ.filter (fun b => color b = c)).card)
    (H : NeckRepair.Approx t B color v) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ B + 48*t^3 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  obtain ⟨σ,fair,cuts,bad⟩ := repair color v ht hv H (24*t^2) univ hc
  refine ⟨σ,by convert cuts using 1; ring,fair,?_⟩
  intro i j
  obtain ⟨C,hC,best⟩ := exists_max_image (insert (0:ℝ) ((part univ σ j).image v)) id
    ⟨0,mem_insert_self _ _⟩
  have pos : 0 ≤ C := best 0 (mem_insert_self _ _)
  have bound : load v univ σ j - load v univ σ i ≤ C := by
    by_contra! edge
    obtain ⟨w,hw,r,_,_⟩ := width color v univ
    have hw' : 0 < w+1 := by linarith
    have hr : Wide color v univ (w+1) :=
      fun b hb c hc he => (r b hb c hc he).trans (by linarith)
    have e := bad i j C pos (fun g hg => best _ (mem_insert_of_mem (mem_image_of_mem v hg)))
      edge (w+1) hw' hr
    push_cast at e
    have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
    linarith only [e,ht',energy_nonneg hw' pos (load v univ σ) i j]
  change (∑ b ∈ bundle_of σ j, v b) - (∑ b ∈ bundle_of σ i, v b) ≤ C at bound
  rcases mem_insert.mp hC with e|e
  · left; linarith
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp e
    change b ∈ bundle_of σ j at hb
    right
    refine ⟨b,hb,?_⟩
    rw [sum_erase_eq_sub hb]
    linarith

namespace NeckRepair
open Finset

def ContinuousInput {n k : ℕ} (t B : ℕ) (color : Fin n → Fin k) :=
  ∀ (A : Finset (Fin n)) (w : Fin n → ℝ), Counts t color A → (∀ b, 0 ≤ w b) →
    ∃ x : Fin t → Fin n → ℝ, (∀ i b, 0 ≤ x i b) ∧ (∀ b, ∑ i, x i b = 1) ∧
      (∀ i c, ∑ b ∈ A.filter (fun b => color b = c), x i b =
        (((A.filter (fun b => color b = c)).card / t : ℕ) : ℝ)) ∧
      (∀ i j, ∑ b ∈ A, w b * x i b = ∑ b ∈ A, w b * x j b) ∧
      ∀ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) → open_necklace_cuts σ ≤ B

/-- Round the restriction to the active indices. On all other indices we are
free to take any recipient having positive share in the original split. -/
private lemma round_active {n k t : ℕ} (color : Fin n → Fin k) (A : Finset (Fin n))
    (f : Fin n → ℝ) (q : Fin k → ℕ) (w u : ℝ) (hw : 0 ≤ w)
    (hf : ∀ b ∈ A, 0 ≤ f b ∧ f b ≤ w)
    (x : Fin t → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hcol : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ A.filter (fun b => color b = c), x i b = q c)
    (hu : ∀ i, ∑ b ∈ A, f b * x i b = u) :
    ∃ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((part A σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i j, |load f A σ i - load f A σ j| ≤ 2 * ((t-1:ℕ):ℝ) * w := by
  classical
  let N := Fintype.card ↥A
  let p : Fin N ≃ ↥A := (Fintype.equivFin ↥A).symm
  let g : Fin N → Fin n := fun r => (p r).val
  have inj : Function.Injective g := fun _ _ e => p.injective (Subtype.ext e)
  have cover : univ.image g = A := by
    ext b
    constructor
    · intro hb
      obtain ⟨r, _, rfl⟩ := mem_image.mp hb
      exact (p r).property
    · intro hb
      exact mem_image.mpr ⟨p.symm ⟨b, hb⟩, mem_univ _, by simp [g]⟩
  have quota (i : Fin t) (c : Fin k) :
      ∑ r ∈ univ.filter (fun r => color (g r) = c), x i (g r) = q c := by
    have h := hq i c
    rwa [← cover, filter_image, sum_image inj.injOn] at h
  have mass (i : Fin t) : ∑ r, f (g r) * x i (g r) = u := by
    have h := hu i
    rwa [← cover, sum_image inj.injOn] at h
  obtain ⟨τ, hτ, hc, hd⟩ := necklace_fair_rounding_discrepancy
    (fun r => color (g r)) (fun r => f (g r)) q w u hw
    (fun r => hf (g r) (p r).property) (fun i r => x i (g r))
    (fun i r => hx i (g r)) (fun r => hcol (g r)) quota mass
  have pos (b : Fin n) : ∃ i, 0 < x i b := by
    by_contra! h
    have s : ∑ i, x i b ≤ 0 := sum_nonpos fun i _ => h i
    rw [hcol] at s
    exact one_pos.not_ge s
  choose a ha using pos
  let σ (b : Fin n) := if hb : b ∈ A then τ (p.symm ⟨b, hb⟩) else a b
  have onG (r : Fin N) : σ (g r) = τ r := by simp [σ, g, (p r).property]
  have eq (i : Fin t) : part A σ i = (bundle_of τ i).image g := by
    unfold part
    rw [← cover, filter_image]
    simp only [onG, bundle_of]
  have cost (i : Fin t) : load f A σ i = ∑ r ∈ bundle_of τ i, f (g r) := by
    unfold load
    rw [eq, sum_image inj.injOn]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro b
    by_cases hb : b ∈ A
    · obtain ⟨r, _, rfl⟩ := mem_image.mp (show b ∈ univ.image g by rwa [cover])
      rw [onG]
      exact hτ r
    · simpa [σ, hb] using ha b
  · intro i c
    rw [eq, filter_image, card_image_of_injective _ inj]
    exact hc i c
  · intro i j
    rw [cost i, cost j]
    exact hd i j

lemma residual {n k t B : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (ht : 2 ≤ t) (ci : ContinuousInput t B color)
    (A : Finset (Fin n)) (ha : Counts t color A) (w : ℝ) (hw : 0 ≤ w)
    (hwid : Wide color v A w) :
    ∃ σ : Fin n → Fin t, Fair color A σ ∧ open_necklace_cuts σ ≤ B ∧
      ∀ i j, |load v A σ i - load v A σ j| ≤ 2 * ((t-1:ℕ):ℝ) * w := by
  classical
  have base (c : Fin k) : ∃ a : ℝ, ∀ b ∈ A, color b = c →
      0 ≤ v b - a ∧ v b - a ≤ w := by
    by_cases h : (A.filter (fun b => color b = c)).Nonempty
    · obtain ⟨d, hd, least⟩ := exists_min_image _ v h
      obtain ⟨hdA, hdc⟩ := mem_filter.mp hd
      exact ⟨v d, fun b hb e => ⟨sub_nonneg.mpr (least b (mem_filter.mpr ⟨hb, e⟩)),
        hwid b hb d hdA (e.trans hdc.symm)⟩⟩
    · exact ⟨0, fun b hb e => (h ⟨b, mem_filter.mpr ⟨hb, e⟩⟩).elim⟩
  choose a ha' using base
  let f (b : Fin n) := max (v b - a (color b)) 0
  have nonneg (b : Fin n) : 0 ≤ f b := le_max_right _ _
  have eq (b : Fin n) (hb : b ∈ A) : f b = v b - a (color b) :=
    max_eq_left (ha' _ b hb rfl).1
  have hf (b : Fin n) (hb : b ∈ A) : 0 ≤ f b ∧ f b ≤ w := by
    rw [eq b hb]
    exact ha' _ b hb rfl
  obtain ⟨x, hx, hcol, hq, heq, cuts⟩ := ci A f ha nonneg
  let q (c : Fin k) := (A.filter (fun b => color b = c)).card / t
  let i₀ : Fin t := ⟨0, by omega⟩
  obtain ⟨σ, hs, hc, hd⟩ := round_active color A f q w (∑ b ∈ A, f b * x i₀ b)
    hw hf x hx hcol hq (fun i => heq i i₀)
  refine ⟨σ, fun i j c => (hc i c).trans (hc j c).symm, cuts σ hs, ?_⟩
  have offset (i : Fin t) : (∑ b ∈ part A σ i, a (color b)) = ∑ c, (q c : ℝ) * a c := by
    calc
      _ = ∑ c, ∑ _b ∈ (part A σ i).filter (fun b => color b = c), a c := by
        simp_rw [sum_filter]
        rw [sum_comm]
        simp
      _ = _ := by simp_rw [sum_const, nsmul_eq_mul, hc]
  have shift (i : Fin t) : load f A σ i = load v A σ i - ∑ c, (q c : ℝ) * a c := by
    unfold load
    rw [← offset i, ← sum_sub_distrib]
    exact sum_congr rfl fun b hb => eq b (mem_filter.mp hb).1
  intro i j
  have h := hd i j
  rw [shift i, shift j, sub_sub_sub_cancel_right] at h
  exact h

end NeckRepair

theorem fair_ef1_necklace_extra_cuts {n t k : ℕ} (ht : 2 ≤ t)
    (color : Fin n → Fin k) (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b)
    (hc : ∀ c, t ∣ (Finset.univ.filter (fun b => color b = c)).card)
    (split : NeckRepair.ContinuousInput t ((t-1)*(k+1)) color) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*(k+1) + 48*t^3 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  exact necklace_ef1_repair color v ht hv hc (NeckRepair.residual color v ht split)
