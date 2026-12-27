import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_replicated_capped_reserve_trap

Topic: social_choice   Node: 1d1ac29c8437

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare arXiv:2302.01989 Proposition 8 and ejr_pooled_reserve_trap. Experiments 83516 and 83525 found small examples, 83555 gives a family in which all voter groups including partial copies are tested.

For every positive natural number h, there is a profile with 702h voters, 33 candidates and a set T of eight candidates with the following properties. Say that a partial committee X has capped credits at t if there are nonnegative rational credits of at most t divided by the voter count per voter, summing to at most t minus the cardinality of X. For every positive r and every r-cohesive group at size t in which each voter approves fewer than r members of X, the sum over its members of credit divided by r minus their own approval count in X must be at least one. T has capped credits separately for every integer t from 8 to 33 inclusive. No candidate outside T can be added to give both EJR at size 9 and capped credits at 26.
-/

namespace EJRScale
open Finset

private abbrev V (h : ℕ) := Fin (702*h)
private abbrev Seat := Fin 33
private def I (h : ℕ) : Finset (V h) := univ.filter fun v => v.val < 156*h
private def B (h : ℕ) (j : Fin 2) : Finset (V h) :=
  univ.filter fun v => (156+243*j.val)*h ≤ v.val ∧ v.val < (162+243*j.val)*h
private def C (h : ℕ) (j : Fin 2) : Finset (V h) :=
  univ.filter fun v => (162+243*j.val)*h ≤ v.val ∧ v.val < (399+243*j.val)*h
private def F (h : ℕ) : Finset (V h) :=
  univ.filter fun v => 642*h ≤ v.val ∧ v.val < 679*h
private def R (h : ℕ) (j : Fin 2) := B h j ∪ C h j
private def H (h : ℕ) (j : Fin 2) := I h ∪ B h j
private def W : Finset Seat := {0,1,2,3,4,5,6,7}

private def shared (j : Fin 2) : Finset Seat :=
  if j = 0 then {8,9,10,11,12,13} else {14,15,16,17,18,19}
private def regional (j : Fin 2) : Finset Seat :=
  if j = 0 then {1,2,3,20,21,22,23,24,25} else {4,5,6,26,27,28,29,30,31}

variable {h : ℕ}

private def A (v : V h) : Finset Seat :=
  (if v ∈ I h then {0} else ∅) ∪
  (if v ∈ H h 0 then shared 0 else ∅) ∪
  (if v ∈ H h 1 then shared 1 else ∅) ∪
  (if v ∈ R h 0 then regional 0 else ∅) ∪
  (if v ∈ R h 1 then regional 1 else ∅) ∪
  (if v ∈ F h then {32} else ∅)

private def hits (T : Finset Seat) (v : V h) := (A v ∩ T).card

private lemma cardSpan {n : ℕ} (a z : ℕ) (hz : z ≤ n) :
    ((univ : Finset (Fin n)).filter fun v => a ≤ v.val ∧ v.val < z).card = z-a := by
  let S := (univ : Finset (Fin n)).filter fun v => a ≤ v.val ∧ v.val < z
  have eq : S.image Fin.val = Ico a z := by
    ext i
    simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hi
      exact ⟨⟨i,hi.2.trans_le hz⟩, hi, rfl⟩
  change S.card = _
  rw [← card_image_of_injective S Fin.val_injective, eq, Nat.card_Ico]

private lemma sizeI (h : ℕ) : (I h).card = 156*h := by
  have hs := cardSpan (n := 702*h) 0 (156*h) (by omega)
  simpa only [I, Nat.zero_le, true_and, Nat.sub_zero] using hs

private lemma sizeB (h : ℕ) (j : Fin 2) : (B h j).card = 6*h := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · change ((univ : Finset (V h)).filter fun v =>
      156*h ≤ v.val ∧ v.val < 162*h).card = 6*h
    rw [cardSpan] <;> omega
  · change ((univ : Finset (V h)).filter fun v =>
      399*h ≤ v.val ∧ v.val < 405*h).card = 6*h
    rw [cardSpan] <;> omega

private lemma sizeC (h : ℕ) (j : Fin 2) : (C h j).card = 237*h := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · change ((univ : Finset (V h)).filter fun v =>
      162*h ≤ v.val ∧ v.val < 399*h).card = 237*h
    rw [cardSpan] <;> omega
  · change ((univ : Finset (V h)).filter fun v =>
      405*h ≤ v.val ∧ v.val < 642*h).card = 237*h
    rw [cardSpan] <;> omega

private lemma sizeF (h : ℕ) : (F h).card = 37*h := by
  rw [F, cardSpan] <;> omega

private lemma sizeW : W.card = 8 := by decide

private lemma memI0 (v : V h) : v ∈ I h ↔ v.val < 156*h := by
  simp only [I, mem_filter, mem_univ, true_and]

private lemma memB0 (v : V h) : v ∈ B h 0 ↔ 156*h ≤ v.val ∧ v.val < 162*h := by
  simp only [B, mem_filter, mem_univ, true_and] <;> rfl

private lemma memB1 (v : V h) : v ∈ B h 1 ↔ 399*h ≤ v.val ∧ v.val < 405*h := by
  simp only [B, mem_filter, mem_univ, true_and] <;> rfl

private lemma memC0 (v : V h) : v ∈ C h 0 ↔ 162*h ≤ v.val ∧ v.val < 399*h := by
  simp only [C, mem_filter, mem_univ, true_and] <;> rfl

private lemma memC1 (v : V h) : v ∈ C h 1 ↔ 405*h ≤ v.val ∧ v.val < 642*h := by
  simp only [C, mem_filter, mem_univ, true_and] <;> rfl

private lemma memF0 (v : V h) : v ∈ F h ↔ 642*h ≤ v.val ∧ v.val < 679*h := by
  simp only [F, mem_filter, mem_univ, true_and]

private lemma disH (h : ℕ) (j : Fin 2) : Disjoint (I h) (B h j) := by
  apply disjoint_left.mpr
  intro v hv hw
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [memI0, memB0, memB1] at hv hw <;> omega

private lemma disR (h : ℕ) (j : Fin 2) : Disjoint (B h j) (C h j) := by
  apply disjoint_left.mpr
  intro v hv hw
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [memB0, memB1, memC0, memC1] at hv hw <;> omega

private lemma sizeR (h : ℕ) (j : Fin 2) : (R h j).card = 243*h := by
  rw [R, card_union_of_disjoint (disR h j), sizeB, sizeC] <;> omega

private lemma sizeH (h : ℕ) (j : Fin 2) : (H h j).card = 162*h := by
  rw [H, card_union_of_disjoint (disH h j), sizeI, sizeB] <;> omega

private lemma ballotI (v : V h) (hv : v ∈ I h) :
    A v = ({0} : Finset Seat) ∪ shared 0 ∪ shared 1 := by
  rw [memI0] at hv
  simp only [A, H, R, mem_union, memI0, memB0, memB1, memC0, memC1, memF0]
  simp (disch := omega) only [if_pos, if_neg, union_empty, empty_union]

private lemma ballotB (j : Fin 2) (v : V h) (hv : v ∈ B h j) :
    A v = shared j ∪ regional j := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  all_goals
    simp only [A, H, R, mem_union, memI0, memB0, memB1, memC0, memC1, memF0] at hv ⊢
    simp (disch := omega) only [if_pos, if_neg, union_empty, empty_union]

private lemma ballotC (j : Fin 2) (v : V h) (hv : v ∈ C h j) :
    A v = regional j := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  all_goals
    simp only [A, H, R, mem_union, memI0, memB0, memB1, memC0, memC1, memF0] at hv ⊢
    simp (disch := omega) only [if_pos, if_neg, union_empty, empty_union]

private lemma ballotF (v : V h) (hv : v ∈ F h) : A v = {32} := by
  rw [memF0] at hv
  simp only [A, H, R, mem_union, memI0, memB0, memB1, memC0, memC1, memF0]
  simp (disch := omega) only [if_pos, if_neg, union_empty, empty_union]

private lemma hitI (v : V h) (hv : v ∈ I h) : hits W v = 1 := by
  rw [hits, ballotI v hv] <;> decide

private lemma hitR (j : Fin 2) (v : V h) (hv : v ∈ R h j) : hits W v = 3 := by
  rcases mem_union.mp hv with hb | hc
  · rw [hits, ballotB j v hb]
    fin_cases j <;> decide
  · rw [hits, ballotC j v hc]
    fin_cases j <;> decide

private lemma hitF (v : V h) (hv : v ∈ F h) : hits W v = 0 := by
  rw [hits, ballotF v hv] <;> decide

private lemma degreeC (j : Fin 2) (v : V h) (hv : v ∈ C h j) : (A v).card = 9 := by
  rw [ballotC j v hv]
  fin_cases j <;> decide

private lemma degreeHB (j : Fin 2) (v w : V h) (hv : v ∈ I h) (hw : w ∈ B h j) :
    (A v ∩ A w).card ≤ 6 := by
  rw [ballotI v hv, ballotB j w hw]
  fin_cases j <;> decide

private lemma memChoice (p : Prop) [Decidable p] (S : Finset Seat) (c : Seat) :
    c ∈ (if p then S else ∅) ↔ p ∧ c ∈ S := by
  by_cases hp : p <;> simp [hp]

private lemma inBallot (v : V h) (c : Seat) : c ∈ A v ↔
    (((((v ∈ I h ∧ c = 0) ∨ (v ∈ H h 0 ∧ c ∈ shared 0)) ∨
       (v ∈ H h 1 ∧ c ∈ shared 1)) ∨ (v ∈ R h 0 ∧ c ∈ regional 0)) ∨
       (v ∈ R h 1 ∧ c ∈ regional 1)) ∨ (v ∈ F h ∧ c = 32) := by
  simp only [A, mem_union, memChoice, mem_singleton]

private lemma seatCases (c : Seat) : c ∉ W →
    c ≠ 0 ∧ ((c ∈ shared 0 ∧ c ∉ shared 1 ∧ c ∉ regional 0 ∧ c ∉ regional 1 ∧ c ≠ 32) ∨
    (c ∉ shared 0 ∧ c ∈ shared 1 ∧ c ∉ regional 0 ∧ c ∉ regional 1 ∧ c ≠ 32) ∨
    (c ∉ shared 0 ∧ c ∉ shared 1 ∧ c ∈ regional 0 ∧ c ∉ regional 1 ∧ c ≠ 32) ∨
    (c ∉ shared 0 ∧ c ∉ shared 1 ∧ c ∉ regional 0 ∧ c ∈ regional 1 ∧ c ≠ 32) ∨
    (c ∉ shared 0 ∧ c ∉ shared 1 ∧ c ∉ regional 0 ∧ c ∉ regional 1 ∧ c = 32)) := by
  fin_cases c <;> decide

private lemma col (h : ℕ) (c : Seat) (hc : c ∉ W) :
    (∃ j, ∀ v, c ∈ A v ↔ v ∈ H h j) ∨ (∃ j, ∀ v, c ∈ A v ↔ v ∈ R h j) ∨
    (∀ v, c ∈ A v ↔ v ∈ F h) := by
  obtain ⟨nz,hh⟩ := seatCases c hc
  rcases hh with ⟨a,b,d,e,f⟩|⟨a,b,d,e,f⟩|⟨a,b,d,e,f⟩|⟨a,b,d,e,f⟩|⟨a,b,d,e,f⟩
  · exact Or.inl ⟨0, fun v => by simp [inBallot, nz, a,b,d,e,f]⟩
  · exact Or.inl ⟨1, fun v => by simp [inBallot, nz, a,b,d,e,f]⟩
  · exact Or.inr (Or.inl ⟨0, fun v => by simp [inBallot, nz, a,b,d,e,f]⟩)
  · exact Or.inr (Or.inl ⟨1, fun v => by simp [inBallot, nz, a,b,d,e,f]⟩)
  · subst c
    exact Or.inr (Or.inr (fun v => by simp [inBallot, nz, a,b,d,e]))

private lemma cohBySeats {G : Finset (V h)} {t r : ℕ} (S : Finset Seat)
    (bound : r * (702*h) ≤ G.card * t) (count : r ≤ S.card)
    (sub : ∀ v ∈ G, S ⊆ A v) : is_ejr_cohesive_group A t r G := by
  refine ⟨bound,count.trans (card_le_card ?_)⟩
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _, fun v hv => sub v hv hc⟩

private lemma cohI (h : ℕ) : is_ejr_cohesive_group A 9 2 (I h) := by
  refine cohBySeats (shared 0) (by rw [sizeI] <;> omega) (by decide) ?_
  intro v hv
  rw [ballotI v hv]
  exact fun c hc => mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hc)))

private lemma cohH (h : ℕ) (j : Fin 2) : is_ejr_cohesive_group A 26 6 (H h j) := by
  refine cohBySeats (shared j) (by rw [sizeH] <;> omega) (by fin_cases j <;> decide) ?_
  intro v hv
  rcases mem_union.mp hv with hi|hb
  · rw [ballotI v hi]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact fun c hc => mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hc)))
    · exact fun c hc => mem_union.mpr (Or.inr hc)
  · rw [ballotB j v hb]
    exact fun c hc => mem_union.mpr (Or.inl hc)

private lemma cohR (h : ℕ) (j : Fin 2) : is_ejr_cohesive_group A 26 9 (R h j) := by
  refine cohBySeats (regional j) (by rw [sizeR] <;> omega) (by fin_cases j <;> decide) ?_
  intro v hv
  rcases mem_union.mp hv with hb|hc
  · rw [ballotB j v hb]
    exact fun c hmem => mem_union.mpr (Or.inr hmem)
  · rw [ballotC j v hc] <;> exact Subset.rfl

private lemma commonF (h : ℕ) : ∃ c, ∀ v ∈ F h, c ∈ A v := by
  refine ⟨32, fun v hv => ?_⟩
  rw [ballotF v hv]
  exact mem_singleton_self _

end EJRScale

namespace EJRScale
open Finset
variable {h : ℕ}

private def safe (h : ℕ) (T : Finset Seat) (t : ℕ) : Prop :=
  ∃ q : V h → ℚ, (∀ v, 0 ≤ q v) ∧ (∀ v, q v ≤ (t : ℚ)/(702*h)) ∧
  (∑ v, q v) + (T.card : ℚ) ≤ (t : ℚ) ∧
  ∀ r : ℕ, 1 ≤ r → ∀ G : Finset (V h), is_ejr_cohesive_group A t r G →
    (∀ v ∈ G, hits T v < r) → 1 ≤ ∑ v ∈ G, q v / ((r - hits T v : ℕ) : ℚ)

end EJRScale

namespace EJRScale
open Finset

variable {h : ℕ}

private lemma apartR (j l : Fin 2) (ne : j ≠ l) (v : V h)
    (hv : v ∈ R h j) (hw : v ∈ R h l) : False := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl <;>
    simp only [R,mem_union,memB0,memB1,memC0,memC1] at hv hw <;> omega

private lemma apartI (j : Fin 2) (v : V h) (hv : v ∈ R h j) : v ∉ I h := by
  intro hi
  have x := hitR j v hv
  have y := hitI v hi
  omega

private def coveredBlocks (h : ℕ) := I h ∪ (R h 0 ∪ R h 1) ∪ F h

private lemma split_sum (q : V h → ℚ) :
    (∑ v ∈ coveredBlocks h, q v) =
      (∑ v ∈ I h, q v) + (∑ j, ∑ v ∈ R h j, q v) + (∑ v ∈ F h, q v) := by
  have r : Disjoint (R h 0) (R h 1) := by
    rw [disjoint_left]
    intro v hv hw
    exact apartR 0 1 (by decide) v hv hw
  have i : Disjoint (I h) (R h 0 ∪ R h 1) := by
    rw [disjoint_left]
    intro v hv hw
    rcases mem_union.mp hw with hr|hr
    · exact apartI 0 v hr hv
    · exact apartI 1 v hr hv
  have f : Disjoint (I h ∪ (R h 0 ∪ R h 1)) (F h) := by
    rw [disjoint_left]
    intro v hv hw
    have z := hitF v hw
    rcases mem_union.mp hv with hi|hr
    · have x := hitI v hi
      omega
    rcases mem_union.mp hr with ha|ha
    · have x := hitR 0 v ha
      omega
    · have x := hitR 1 v ha
      omega
  rw [coveredBlocks,sum_union f,sum_union i,sum_union r,Fin.sum_univ_two]

private lemma split_lower (q : V h → ℚ) (nn : ∀ v, 0 ≤ q v) :
    (∑ v ∈ I h, q v) + (∑ j, ∑ v ∈ R h j, q v) + (∑ v ∈ F h, q v) ≤ ∑ v, q v := by
  rw [← split_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => nn v)

private lemma otherH (j l : Fin 2) (ne : l ≠ j) (v : V h) (hv : v ∈ B h l) :
    v ∉ H h j := by
  have hl : v ∈ R h l := mem_union_left _ hv
  intro hw
  rcases mem_union.mp hw with hi|hb
  · exact apartI l v hl hi
  · exact apartR l j ne v hl (mem_union_left _ hb)

private lemma awayC (j l : Fin 2) (v : V h) (hv : v ∈ C h l) : v ∉ H h j := by
  have hl : v ∈ R h l := mem_union_right _ hv
  intro hw
  rcases mem_union.mp hw with hi|hb
  · exact apartI l v hl hi
  by_cases e : l = j
  · subst l
    exact disjoint_left.mp (disR h j) hb hv
  · exact apartR l j e v hl (mem_union_left _ hb)

private lemma awayF (j : Fin 2) (v : V h) (hv : v ∈ F h) : v ∉ H h j := by
  have z := hitF v hv
  intro hw
  rcases mem_union.mp hw with hi|hb
  · have x := hitI v hi
    omega
  · have x := hitR j v (mem_union_left _ hb)
    omega

private lemma awayRI (j : Fin 2) (v : V h) (hv : v ∈ I h) : v ∉ R h j :=
  fun hr => apartI j v hr hv

private lemma awayFI (v : V h) (hv : v ∈ I h) : v ∉ F h :=
  fun hf => awayF 0 v hf (mem_union_left _ hv)

set_option maxHeartbeats 600000 in
private lemma assign (h : ℕ) (xi xb xc xf : ℚ) :
    ∃ q : V h → ℚ,
     (∀ v, q v = 0 ∨ q v = xi ∨ q v = xb ∨ q v = xc ∨ q v = xf) ∧
     (∀ v ∈ I h, q v = xi) ∧ (∀ j, ∀ v ∈ B h j, q v = xb) ∧
     (∀ j, ∀ v ∈ C h j, q v = xc) ∧ (∀ v ∈ F h, q v = xf) ∧
     (∑ v, q v) = (h : ℚ) * (156*xi + 12*xb + 474*xc + 37*xf) := by
  classical
  let q := fun v : V h =>
    if v ∈ coveredBlocks h then
      if hits W v = 1 then xi else
      if hits W v = 3 then
        if ∃ j, v ∈ B h j then xb else xc
      else xf
    else 0
  have cov (j : Fin 2) (v : V h) (hv : v ∈ R h j) : v ∈ coveredBlocks h := by
    have hr : v ∈ R h 0 ∪ R h 1 := by
      fin_cases j
      · exact mem_union_left _ hv
      · exact mem_union_right _ hv
    exact mem_union_left _ (mem_union_right _ hr)
  have qi (v : V h) (hv : v ∈ I h) : q v = xi := by
    have m : v ∈ coveredBlocks h := mem_union_left _ (mem_union_left _ hv)
    simp [q,m,hitI v hv]
  have qb (j : Fin 2) (v : V h) (hv : v ∈ B h j) : q v = xb := by
    have hr : v ∈ R h j := mem_union_left _ hv
    have ex : ∃ l, v ∈ B h l := ⟨j,hv⟩
    simp only [q,if_pos (cov j v hr),hitR j v hr,if_neg (by decide : ¬ (3 : ℕ) = 1),if_true,if_pos ex]
  have qc (j : Fin 2) (v : V h) (hv : v ∈ C h j) : q v = xc := by
    have hr : v ∈ R h j := mem_union_right _ hv
    have no : ¬ ∃ l, v ∈ B h l := by
      rintro ⟨l,hl⟩
      exact awayC l j v hv (mem_union_right _ hl)
    simp only [q,if_pos (cov j v hr),hitR j v hr,if_neg (by decide : ¬ (3 : ℕ) = 1),if_true,if_neg no]
  have qf (v : V h) (hv : v ∈ F h) : q v = xf := by
    have m : v ∈ coveredBlocks h := mem_union_right _ hv
    simp [q,m,hitF v hv]
  refine ⟨q,?_,qi,qb,qc,qf,?_⟩
  · intro v
    unfold q
    split_ifs <;> simp
  · have eq (S : Finset (V h)) (x : ℚ) (val : ∀ v ∈ S, q v = x) :
        (∑ v ∈ S, q v) = (S.card : ℚ) * x := by
      calc
        _ = ∑ _v ∈ S, x := sum_congr rfl val
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    have r (j : Fin 2) : (∑ v ∈ R h j, q v) = 6*(h : ℚ)*xb + 237*(h : ℚ)*xc := by
      rw [R,sum_union (disR h j),eq _ _ (qb j),eq _ _ (qc j),sizeB,sizeC] <;> push_cast <;> rfl
    have support : (∑ v ∈ coveredBlocks h, q v) = ∑ v, q v := by
      apply sum_subset (subset_univ _)
      intro v _ hv
      simp only [q,if_neg hv]
    rw [← support,split_sum,eq _ _ qi,sizeI,Fin.sum_univ_two,r,r,eq _ _ qf,sizeF]
    push_cast
    ring

end EJRScale

namespace EJRScale
open Finset
variable {h : ℕ}

private lemma forceF (hh : 0 < h) (c : Seat) (j : Fin 2) (support : ∀ v, c ∈ A v ↔ v ∈ H h j)
    (q : V h → ℚ) (nn : ∀ v, 0 ≤ q v) (cap : ∀ v, q v ≤ (26 : ℚ)/(702*h))
    (pay : ∀ r : ℕ, 1 ≤ r → ∀ G : Finset (V h), is_ejr_cohesive_group A 26 r G →
      (∀ v ∈ G, hits (insert c W) v < r) →
        1 ≤ ∑ v ∈ G, q v / ((r - hits (insert c W) v : ℕ) : ℚ)) :
    37/27 ≤ ∑ v ∈ F h, q v := by
  have zero (v : V h) (hv : v ∈ F h) : hits (insert c W) v = 0 := by
    have miss : c ∉ A v := fun a => awayF j v hv ((support v).mp a)
    unfold hits
    rw [inter_insert_of_notMem miss]
    exact hitF v hv
  have exact_price (v : V h) (hv : v ∈ F h) : q v = 26/(702*h : ℚ) := by
    obtain ⟨G,one,sub,size⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hv)
      (show ({v} : Finset (V h)).card ≤ 27*h by rw [card_singleton]; omega)
      (show 27*h ≤ (F h).card by rw [sizeF]; omega)
    have co : is_ejr_cohesive_group A 26 1 G := by
      constructor
      · rw [size]
        omega
      · obtain ⟨a,ok⟩ := commonF h
        exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,fun w hw => ok w (sub hw)⟩⟩
    have lower : 1 ≤ ∑ w ∈ G, q w := by
      refine (pay 1 le_rfl G co (fun w hw => by rw [zero w (sub hw)]; exact Nat.zero_lt_one)).trans_eq ?_
      exact sum_congr rfl fun w hw => by rw [zero w (sub hw)]; norm_num
    apply le_antisymm (cap v)
    by_contra! bad
    have strict : ∑ w ∈ G, q w < ∑ _ ∈ G, (26 : ℚ)/(702*h) :=
      sum_lt_sum (fun w _ => cap w) ⟨v,one (mem_singleton_self _),bad⟩
    have top : ∑ _ ∈ G, (26 : ℚ)/(702*h) = 1 := by
      rw [sum_const,size,nsmul_eq_mul]
      push_cast
      field_simp
      <;> ring
    exact (lower.trans_lt strict).ne top.symm
  rw [sum_congr rfl exact_price,sum_const,sizeF,nsmul_eq_mul]
  push_cast
  field_simp
  <;> norm_num

end EJRScale

namespace EJRScale
open Finset
variable {h : ℕ}

private lemma blocked_forces (c : Seat) (hc : c ∉ W)
    (ej : is_ejr_committee (@A h) 9 (insert c W)) :
    ∃ j, ∀ v : V h, c ∈ A v ↔ v ∈ H h j := by
  obtain ⟨v,hv,paid⟩ := ej.2 2 (by decide) (I h) (cohI h)
  have yes : c ∈ A v := by
    by_contra no
    rw [inter_insert_of_notMem no] at paid
    exact (show ¬ 2 ≤ 1 by decide) (paid.trans (hitI v hv).le)
  rcases col h c hc with ok | ⟨j,hj⟩ | hf
  · exact ok
  · have bad : (1 : ℕ) = 3 := (hitI v hv).symm.trans (hitR j v ((hj v).mp yes))
    omega
  · have bad : (1 : ℕ) = 0 := (hitI v hv).symm.trans (hitF v ((hf v).mp yes))
    omega

private lemma blocked_cap (hh : 0 < h) (q : V h → ℚ)
    (cap : ∀ v, q v ≤ (26 : ℚ) / (702*h)) (k : Fin 2) :
    (∑ v ∈ B h k, q v) ≤ 6/27 := by
  have pos : 0 < (h : ℚ) := by exact_mod_cast hh
  calc
    _ ≤ ∑ _v ∈ B h k, (26 : ℚ) / (702*h) := sum_le_sum fun v _ => cap v
    _ = 6/27 := by
      rw [sum_const,sizeB,nsmul_eq_mul]
      push_cast
      field_simp
      <;> ring


private lemma blocked_pair (T : Finset Seat) (q : V h → ℚ)
    (pay : ∀ r : ℕ, 1 ≤ r → ∀ G : Finset (V h), is_ejr_cohesive_group A 26 r G →
      (∀ v ∈ G, hits T v < r) → 1 ≤ ∑ v ∈ G, q v / ((r - hits T v : ℕ) : ℚ))
    (r a b : ℕ) (X Y : Finset (V h)) (dis : Disjoint X Y) (la : a < r) (lb : b < r)
    (co : is_ejr_cohesive_group A 26 r (X ∪ Y))
    (hx : ∀ v ∈ X, hits T v = a) (hy : ∀ v ∈ Y, hits T v = b) :
    1 ≤ (∑ v ∈ X, q v) / ((r - a : ℕ) : ℚ) + (∑ v ∈ Y, q v) / ((r - b : ℕ) : ℚ) := by
  have small (v : V h) (hv : v ∈ X ∪ Y) : hits T v < r := by
    rcases mem_union.mp hv with x | y
    · exact (hx v x).trans_lt la
    · exact (hy v y).trans_lt lb
  have flat (z : ℕ) (G : Finset (V h)) (eq : ∀ v ∈ G, hits T v = z) :
      (∑ v ∈ G, q v / ((r - hits T v : ℕ) : ℚ)) =
        (∑ v ∈ G, q v) / ((r - z : ℕ) : ℚ) := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun v hv => by rw [eq v hv]
  have amount := pay r (by omega) (X ∪ Y) co small
  rw [sum_union dis,flat a X hx,flat b Y hy] at amount
  exact amount

set_option maxHeartbeats 1800000 in
private lemma blocked (hh : 0 < h) (c : Seat) (hc : c ∉ W)
    (ej : is_ejr_committee (A (h := h)) 9 (insert c W)) : ¬ safe h (insert c W) 26 := by
  obtain ⟨j,support⟩ := blocked_forces (h := h) c hc ej
  obtain ⟨l,ne⟩ : ∃ l : Fin 2, l ≠ j := by
    fin_cases j
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  rintro ⟨q,nn,cap,budget,pay⟩
  have limit : ∀ v, q v ≤ (26 : ℚ)/(702*h) := by
    simpa only [Nat.cast_ofNat] using cap
  have gain (v : V h) (hv : v ∈ H h j) : hits (insert c W) v = hits W v + 1 := by
    unfold hits
    rw [inter_insert_of_mem ((support v).mpr hv),
      card_insert_of_notMem (fun a => hc (mem_inter.mp a).2)]
  have same (v : V h) (hv : v ∉ H h j) : hits (insert c W) v = hits W v := by
    have no : c ∉ A v := fun a => hv ((support v).mp a)
    unfold hits
    rw [inter_insert_of_notMem no]
  have newI (v : V h) (hv : v ∈ I h) : hits (insert c W) v = 2 := by
    rw [gain v (mem_union.mpr (Or.inl hv)), hitI v hv]
  have newB (v : V h) (hv : v ∈ B h j) : hits (insert c W) v = 4 := by
    rw [gain v (mem_union.mpr (Or.inr hv)), hitR j v (mem_union.mpr (Or.inl hv))]
  have oldB (v : V h) (hv : v ∈ B h l) : hits (insert c W) v = 3 := by
    rw [same v (otherH j l ne v hv)]
    exact hitR l v (mem_union.mpr (Or.inl hv))
  have oldC (k : Fin 2) (v : V h) (hv : v ∈ C h k) : hits (insert c W) v = 3 := by
    rw [same v (awayC j k v hv)]
    exact hitR k v (mem_union.mpr (Or.inr hv))
  have bound (k : Fin 2) : (∑ v ∈ B h k, q v) ≤ 6/27 :=
    blocked_cap hh q limit k
  have iCost : (4:ℚ)*(1-6/(27*3)) ≤ ∑ v ∈ I h, q v := by
    have amount := blocked_pair (insert c W) q pay 6 2 3 (I h) (B h l) (disH h l)
      (by decide) (by decide) (cohH h l) newI oldB
    norm_num at amount
    linarith only [amount,bound l]
  have rOther : (6:ℚ) ≤ ∑ v ∈ R h l, q v := by
    have amount := blocked_pair (insert c W) q pay 9 3 3 (B h l) (C h l) (disR h l)
      (by decide) (by decide) (cohR h l) oldB (oldC l)
    norm_num at amount
    rw [R,sum_union (disR h l)]
    linarith only [amount]
  have rOwn : (6:ℚ) - 6/(27*5) ≤ ∑ v ∈ R h j, q v := by
    have amount := blocked_pair (insert c W) q pay 9 4 3 (B h j) (C h j) (disR h j)
      (by decide) (by decide) (cohR h j) newB (oldC j)
    norm_num at amount
    rw [R,sum_union (disR h j)]
    linarith only [amount,bound j]
  have rCost : (12:ℚ) - 6/(27*5) ≤ ∑ k, ∑ v ∈ R h k, q v := by
    have out : j ∉ ({l} : Finset (Fin 2)) := fun u => ne (mem_singleton.mp u).symm
    have cover : ({j,l} : Finset (Fin 2)) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,Fintype.card_fin,card_insert_of_notMem out,card_singleton] <;> decide
    rw [← cover,sum_insert out,sum_singleton]
    linarith only [rOwn,rOther]
  have fCost := forceF hh c j support q nn limit pay
  rw [ej.1] at budget
  norm_num at budget
  linarith only [iCost,rCost,fCost,split_lower q nn,budget]

end EJRScale

namespace EJRScale
open Finset

-- Numerators for each of the four voter classes, in units of 1/(scale*h).
private def scale : ℕ := 139754160

private def pay (t : ℕ) : Fin 4 → ℕ :=
  let rate := fun u s : ℕ => scale*t*(s-u)/(702*s)
  let r := max (2*t/9) (if 3 < 3*t/13 then min 6 (3*t/13) else 0)
  let y := rate 3 (min 9 (9*t/26))
  if t = 26 then ![scale*125/4212,scale/27,scale*52/2133,scale/27]
  else ![rate 1 r,y,y,if 702 ≤ 37*t then scale*t/702 else 0]

private def valid (t : ℕ) (x : Fin 4 → ℕ) : Prop :=
  (∀ j : Fin 4, 702*x j ≤ t*scale) ∧
  (156*x 0 + 12*x 1 + 474*x 2 + 37*x 3 + 8*scale ≤ t*scale) ∧
  ∀ a : Fin 10,
    (702*a.val ≤ 156*t → scale*t*(a.val-1) ≤ 702*a.val*x 0) ∧
    (702*a.val ≤ 162*t → 3 < a.val → a.val ≤ 6 →
      (scale*t*(a.val-1) ≤ 702*a.val*x 0 ∧ scale*t*(a.val-3) ≤ 702*a.val*x 1) ∨ (t = 26 ∧ a.val = 6)) ∧
    (702*a.val ≤ 243*t →
      (scale*t*(a.val-3) ≤ 702*a.val*x 1 ∧ scale*t*(a.val-3) ≤ 702*a.val*x 2) ∨ (t = 26 ∧ a.val = 9)) ∧
    (702*a.val ≤ 37*t → scale*t*a.val ≤ 702*a.val*x 3)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma checked : ∀ t : Fin 34, 8 ≤ t.val → valid t.val (pay t.val) := by
  unfold valid
  decide +kernel

end EJRScale

namespace EJRScale
open Finset
variable {h : ℕ}

private def price (h x : ℕ) : ℚ := (x : ℚ) / (scale*h)

private lemma scale_pos : (0 : ℚ) < scale := by norm_num [scale]

private lemma uniform (hh : 0 < h) {t r : ℕ} (hr : 0 < r) {G : Finset (V h)} {q : V h → ℚ}
    (co : is_ejr_cohesive_group A t r G) (low : ∀ v ∈ G, hits W v < r)
    (bd : ∀ v ∈ G, ∃ x, q v = price h x ∧ scale*t*(r - hits W v) ≤ 702*r*x) :
    1 ≤ ∑ v ∈ G, q v / ((r - hits W v : ℕ) : ℚ) := by
  calc
    _ ≤ ∑ _ ∈ G, (t : ℚ)/(702*r*h) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (show 702*r*h ≤ G.card*t by
        rw [mul_comm 702 r,mul_assoc]; exact co.1)
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      obtain ⟨a,e,z⟩ := bd v hv
      have d : 0 < r - hits W v := Nat.sub_pos_of_lt (low v hv)
      have z' : (scale : ℚ)*t*((r - hits W v : ℕ) : ℚ) ≤ 702*(r : ℚ)*a := by exact_mod_cast z
      have pos := scale_pos
      rw [e,price]
      field_simp
      linarith only [z']

private lemma full_slice (hh : 0 < h) {q : V h → ℚ} {S : Finset (V h)}
    {x w : ℕ} (r u : ℕ) (size : S.card = w*h)
    (p : ∀ v ∈ S, q v = price h x) (hit : ∀ v ∈ S, hits W v = u) :
    ∑ v ∈ S, q v / ((r - hits W v : ℕ) : ℚ) =
      ((w : ℚ)*x/scale) / ((r-u : ℕ) : ℚ) := by
  have e (v) (hv : v ∈ S) :
      q v / ((r - hits W v : ℕ) : ℚ) = price h x / ((r-u : ℕ) : ℚ) := by rw [p v hv,hit v hv]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,size,← mul_div_assoc]
  congr 1
  push_cast
  have pos := scale_pos
  unfold price
  field_simp
private lemma common {t r : ℕ} {G : Finset (V h)} (co : is_ejr_cohesive_group A t r G)
    (low : ∀ v ∈ G, hits W v < r) (ne : G.Nonempty) :
    ∃ c ∉ W, ∀ v ∈ G, c ∈ A v := by
  by_contra! no
  obtain ⟨i,hi⟩ := ne
  apply (low i hi).not_ge
  apply co.2.trans
  apply card_le_card
  intro c hc
  have all := (mem_filter.mp hc).2
  refine mem_inter.mpr ⟨all i hi,?_⟩
  by_contra miss
  obtain ⟨j,hj,hout⟩ := no c miss
  exact hout (all j hj)

set_option maxHeartbeats 3000000 in
private lemma safe_all (hh : 0 < h) (t : ℕ) (lo : 8 ≤ t) (ht : t ≤ 33) : safe h W t := by
  let x := pay t
  have cert : valid t x := checked ⟨t,by omega⟩ lo
  obtain ⟨lim,budget,test⟩ := cert
  obtain ⟨q,menu,qi,qb,qc,qf,qsum⟩ :=
    assign h (price h (x 0)) (price h (x 1)) (price h (x 2)) (price h (x 3))
  have pos := scale_pos
  have bounds (j) : 0 ≤ price h (x j) ∧ price h (x j) ≤ (t : ℚ)/(702*h) := by
    have z : 702*(x j : ℚ) ≤ (t : ℚ)*scale := by exact_mod_cast lim j
    unfold price
    constructor
    · positivity
    · field_simp
      linarith only [z]
  have both (v : V h) : 0 ≤ q v ∧ q v ≤ (t : ℚ)/(702*h) := by
    rcases menu v with e|e|e|e|e <;> rw [e]
    · exact ⟨le_rfl,by positivity⟩
    all_goals exact bounds _
  refine ⟨q,fun v => (both v).1,fun v => (both v).2,?_,?_⟩
  · rw [sizeW,qsum,Nat.cast_ofNat]
    have b' : 156*(x 0 : ℚ)+12*x 1+474*x 2+37*x 3+8*scale ≤ (t : ℚ)*scale :=
      by exact_mod_cast budget
    unfold price
    field_simp
    linarith only [b']
  intro r hr G co low
  have p := co.1
  have ne := card_pos.mp (Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (Nat.mul_pos hr (Nat.mul_pos (by decide : 0 < 702) hh)) p))
  obtain ⟨c,hc,all⟩ := common co low ne
  have ratio (X : Finset (V h)) (w : ℕ) (sz : X.card = w*h) (inc : G ⊆ X) : 702*r ≤ w*t := by
    apply Nat.le_of_mul_le_mul_right _ hh
    rw [mul_comm 702 r,mul_assoc,mul_right_comm w t h,← sz]
    exact p.trans (Nat.mul_le_mul_right _ (card_le_card inc))
  have sub (X : Finset (V h)) (e : ∀ v, c ∈ A v ↔ v ∈ X) : G ⊆ X := fun v hv => (e v).mp (all v hv)
  have hasI (j : Fin 2) (inc : G ⊆ H h j) : ∃ v ∈ G, v ∈ I h := by
    by_contra! no
    have sm : G ⊆ B h j := fun v hv => (mem_union.mp (inc hv)).resolve_left (no v hv)
    have z := ratio _ _ (sizeB h j) sm
    omega
  have hasC (j : Fin 2) (inc : G ⊆ R h j) : ∃ v ∈ G, v ∈ C h j := by
    by_contra! no
    have sm : G ⊆ B h j := fun v hv => (mem_union.mp (inc hv)).resolve_right (no v hv)
    have z := ratio _ _ (sizeB h j) sm
    omega
  have atB (j : Fin 2) (v : V h) (hv : v ∈ B h j) := hitR j v (mem_union_left _ hv)
  have atC (j : Fin 2) (v : V h) (hv : v ∈ C h j) := hitR j v (mem_union_right _ hv)
  rcases col h c hc with ⟨j,e⟩|⟨j,e⟩|e
  · have inc := sub _ e
    by_cases pure : G ⊆ I h
    · have sz := ratio _ _ (sizeI h) pure
      have gu := (test ⟨r,by omega⟩).1 sz
      apply uniform hh hr co low
      intro v hv
      exact ⟨_,qi v (pure hv),by rw [hitI v (pure hv)]; exact gu⟩
    obtain ⟨v,vg,vi⟩ := hasI j inc
    obtain ⟨w,wg,miss⟩ := not_subset.mp pure
    have wb := (mem_union.mp (inc wg)).resolve_left miss
    have gt := low w wg
    rw [atB j w wb] at gt
    have deg : r ≤ 6 := by
      apply co.2.trans
      apply le_trans _ (degreeHB j v w vi wb)
      apply card_le_card
      exact fun z hz => mem_inter.mpr ⟨(mem_filter.mp hz).2 v vg,(mem_filter.mp hz).2 w wg⟩
    have sz := ratio _ _ (sizeH h j) inc
    rcases (test ⟨r,by omega⟩).2.1 sz gt deg with ⟨pi,pb⟩|⟨et,er⟩
    · apply uniform hh hr co low
      intro a ha
      rcases mem_union.mp (inc ha) with hi|hb
      · exact ⟨_,qi a hi,by rw [hitI a hi]; exact pi⟩
      · exact ⟨_,qb j a hb,by rw [atB j a hb]; exact pb⟩
    · change t = 26 at et
      change r = 6 at er
      subst t
      subst r
      have eq : G = H h j := eq_of_subset_of_card_le inc (by rw [sizeH]; omega)
      subst G
      rw [H,sum_union (disH h j),full_slice hh 6 1 (sizeI h) qi hitI,
        full_slice hh 6 3 (sizeB h j) (qb j) (atB j)]
      norm_num [x,pay,scale]
  · have inc := sub _ e
    obtain ⟨v,vg,vc⟩ := hasC j inc
    have deg : r ≤ 9 := by
      rw [← degreeC j v vc]
      exact co.2.trans (card_le_card fun z hz => (mem_filter.mp hz).2 v vg)
    have sz := ratio _ _ (sizeR h j) inc
    rcases (test ⟨r,by omega⟩).2.2.1 sz with ⟨pb,pc⟩|⟨et,er⟩
    · apply uniform hh hr co low
      intro a ha
      rcases mem_union.mp (inc ha) with hb|hc'
      · exact ⟨_,qb j a hb,by rw [atB j a hb]; exact pb⟩
      · exact ⟨_,qc j a hc',by rw [atC j a hc']; exact pc⟩
    · change t = 26 at et
      change r = 9 at er
      subst t
      subst r
      have eq : G = R h j := eq_of_subset_of_card_le inc (by rw [sizeR]; omega)
      subst G
      rw [R,sum_union (disR h j),full_slice hh 9 3 (sizeB h j) (qb j) (atB j),
        full_slice hh 9 3 (sizeC h j) (qc j) (atC j)]
      rw [show x 2 = 3407040 by change pay 26 2 = 3407040; decide +kernel]
      norm_num [x,pay,scale]
  · have inc := sub _ e
    have sz := ratio _ _ (sizeF h) inc
    have gu := (test ⟨r,by omega⟩).2.2.2 sz
    apply uniform hh hr co low
    intro v hv
    exact ⟨_,qf v (inc hv),by rw [hitF v (inc hv),Nat.sub_zero]; exact gu⟩

end EJRScale

open Finset EJRScale in

theorem ejr_replicated_capped_reserve_trap (h : ℕ) (hh : 0 < h) :
    ∃ (B : Fin (702*h) → Finset (Fin 33)) (T : Finset (Fin 33)), T.card = 8 ∧
      let holds := fun (X : Finset (Fin 33)) (t : ℕ) =>
        ∃ q : Fin (702*h) → ℚ, (∀ v, 0 ≤ q v) ∧ (∀ v, q v ≤ (t : ℚ)/(702*h)) ∧
        (∑ v, q v) + (X.card : ℚ) ≤ (t : ℚ) ∧
        ∀ r : ℕ, 1 ≤ r → ∀ G, is_ejr_cohesive_group B t r G →
          (∀ v ∈ G, (B v ∩ X).card < r) →
          1 ≤ ∑ v ∈ G, q v / ((r - (B v ∩ X).card : ℕ) : ℚ)
      (∀ t, 8 ≤ t → t ≤ 33 → holds T t) ∧
        ¬ ∃ c ∉ T, is_ejr_committee B 9 (insert c T) ∧ holds (insert c T) 26 := by
  refine ⟨@A h,W,sizeW,safe_all hh,?_⟩
  rintro ⟨c,hc,ej,paid⟩
  exact blocked hh c hc ej paid
