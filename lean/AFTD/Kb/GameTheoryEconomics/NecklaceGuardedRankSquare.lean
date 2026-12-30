import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# necklace_guarded_rank_square

Topic: fair_division   Node: 84753ad34868

Provenance: helper lemma. OP-3243, arXiv:2612.09956, Conjecture 1.2 and §6.2. Necessary rank constraints on a common neighbor of four sharp assignments in the three-row square argument.

On positions 0 through 32 place nine triples of guards starting at 0,4,8,12,16,20,24,27,30. Their designated labels cycle 0,1,2. Consider assignments to three rows keeping at least seven of the nine guards of each designated label in that row, with all three labels distinct within each of (3,7,11) and (15,19,23), with one label 1 in (3,15) and one label 2 in (3,15,7,23). Such an assignment exists with nine cuts, and every such assignment uses at least nine cuts.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace NeckGuard
open Finset

variable {n t : ℕ}

def price (s : Fin n → Fin t) (a : Fin n) : ℕ :=
  (((univ : Finset (Fin n)).filter (fun i =>
    if h : i.val+1 < n then s i ≠ s ⟨i.val+1,h⟩ else false)).filter
      (fun i => i < a)).card

lemma price_bound (s : Fin n → Fin t) (a : Fin n) :
    price s a ≤ open_necklace_cuts s := card_filter_le _ _

lemma increase (s : Fin n → Fin t) {a b : Fin n} (lt : a < b) (ne : s a ≠ s b) :
    price s a < price s b := by
  let T := (univ : Finset (Fin n)).filter (fun i =>
    if h : i.val+1 < n then s i ≠ s ⟨i.val+1,h⟩ else false)
  let D := univ.filter (fun i : Fin n => a < i ∧ s a ≠ s i)
  have hd : D.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,lt,ne⟩⟩
  let j := D.min' hd
  obtain ⟨hj,nd⟩ := (mem_filter.mp (min'_mem D hd)).2
  change a < j at hj
  change s a ≠ s j at nd
  have jb : j ≤ b := min'_le D b (mem_filter.mpr ⟨mem_univ _,lt,ne⟩)
  let u : Fin n := ⟨j.val-1,by omega⟩
  have au : a ≤ u := by change a.val ≤ j.val-1; omega
  have uj : u.val+1 = j.val := by change (j.val-1)+1 = j.val; omega
  have same : s a = s u := by
    by_contra h
    have l : a < u := lt_of_le_of_ne au (fun e => h (congrArg s e))
    have le : j ≤ u := min'_le D u (mem_filter.mpr ⟨mem_univ _,l,h⟩)
    omega
  have cut : u ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h : u.val + 1 < n := by omega
    rw [dif_pos h,show (⟨u.val+1,h⟩ : Fin n) = j from Fin.ext uj,← same]
    exact nd
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_trans (mem_filter.mp hi).2 lt⟩
  · intro back
    have ub : u < b := by omega
    have h := back (show u ∈ T.filter (fun i => i < b) from mem_filter.mpr ⟨cut,ub⟩)
    exact (not_lt.mpr au) (mem_filter.mp h).2

abbrev Word := Fin 33 → Fin 3

def pad (j : Fin 9) : Finset (Fin 33) :=
  let start := if j.val < 6 then 4*j.val else 6+3*j.val
  univ.filter (fun b => start ≤ b.val ∧ b.val < start+3)

def group (i : Fin 3) : Finset (Fin 33) :=
  (univ.filter (fun j : Fin 9 => j.val % 3 = i.val)).biUnion pad

def owner (j : Fin 9) : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
def fixed (s : Word) (i : Fin 3) := (group i).filter (fun b => s b = i)

lemma marker (s : Word) (keep : ∀ i, 7 ≤ (fixed s i).card) (j : Fin 9) :
    ∃ a ∈ pad j, s a = owner j := by
  have size : ∀ j, (group (owner j) \ pad j).card = 6 := by decide +kernel
  by_contra! h
  have sub : fixed s (owner j) ⊆ group (owner j) \ pad j := by
    intro b hb
    obtain ⟨hg,hs⟩ := mem_filter.mp hb
    exact mem_sdiff.mpr ⟨hg,fun hi => h b hi hs⟩
  have bad := (keep (owner j)).trans (card_le_card sub)
  rw [size] at bad
  omega

lemma pinned (s : Word) (budget : open_necklace_cuts s ≤ 8)
    (keep : ∀ i, 7 ≤ (fixed s i).card) :
    ∀ (j : Fin 6), let r : Fin 33 := ⟨4*j.val+3, by omega⟩
                   s r = owner ⟨j.val,by omega⟩ ∨ s r = owner ⟨j.val+1,by omega⟩ := by
  choose a ha same using marker s keep
  have bump (j l : Fin 9) (adj : j.val+1 = l.val) : price s (a j) < price s (a l) := by
    have ord : ∀ j l : Fin 9, j.val+1 = l.val → ∀ b ∈ pad j, ∀ c ∈ pad l, b < c := by
      intro j l eq b hb c hc
      simp only [pad,mem_filter] at hb hc
      split_ifs at hb hc <;> omega
    apply increase s (ord j l adj _ (ha j) _ (ha l))
    rw [same,same]
    exact (show ∀ j l : Fin 9, j.val+1 = l.val → owner j ≠ owner l by decide) j l adj
  have exactPrice (j : Fin 9) : price s (a j) = j.val := by
    have u := (price_bound s (a 8)).trans budget
    have h0 := bump 0 1 rfl
    have h1 := bump 1 2 rfl
    have h2 := bump 2 3 rfl
    have h3 := bump 3 4 rfl
    have h4 := bump 4 5 rfl
    have h5 := bump 5 6 rfl
    have h6 := bump 6 7 rfl
    have h7 := bump 7 8 rfl
    fin_cases j
    · change price s (a 0) = 0; omega
    · change price s (a 1) = 1; omega
    · change price s (a 2) = 2; omega
    · change price s (a 3) = 3; omega
    · change price s (a 4) = 4; omega
    · change price s (a 5) = 5; omega
    · change price s (a 6) = 6; omega
    · change price s (a 7) = 7; omega
    · change price s (a 8) = 8; omega
  intro j
  let p : Fin 9 := ⟨j.val,by omega⟩
  let q : Fin 9 := ⟨j.val+1,by omega⟩
  let r : Fin 33 := ⟨4*j.val+3,by omega⟩
  change s r = owner p ∨ s r = owner q
  have ap : a p < r := by
    have h := (mem_filter.mp (ha p)).2
    simp only [p,j.isLt,if_true] at h
    change (a ⟨j.val,by omega⟩).val < 4*j.val+3
    omega
  have aq : r < a q := by
    have h := (mem_filter.mp (ha q)).2
    simp only [q] at h
    change 4*j.val+3 < (a ⟨j.val+1,by omega⟩).val
    split_ifs at h <;> omega
  rw [← same,← same]
  by_contra! h
  have g := increase s ap (Ne.symm h.1)
  have f := increase s aq h.2
  rw [exactPrice] at g f
  change j.val < price s r at g
  change price s r < j.val+1 at f
  omega

def ranks (a b c d e f : Fin 3) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
  ((if a = 1 then 1 else 0) + (if d = 1 then 1 else 0) : ℕ) = 1 ∧
  ((if a = 2 then 1 else 0) + (if d = 2 then 1 else 0) +
   (if b = 2 then 1 else 0) + (if f = 2 then 1 else 0) : ℕ) = 1

instance (a b c d e f : Fin 3) : Decidable (ranks a b c d e f) := by
  unfold ranks
  infer_instance

lemma impossible (a b c d e f : Fin 3)
    (ha : a = 0 ∨ a = 1) (hb : b = 1 ∨ b = 2) (hc : c = 2 ∨ c = 0)
    (hd : d = 0 ∨ d = 1) (he : e = 1 ∨ e = 2) (hf : f = 2 ∨ f = 0) :
    ¬ ranks a b c d e f := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;>
    rcases hf with rfl|rfl <;> decide

def fits (s : Word) : Prop :=
  (∀ i, 7 ≤ (fixed s i).card) ∧ ranks (s 3) (s 7) (s 11) (s 15) (s 19) (s 23)

instance (s : Word) : Decidable (fits s) := by unfold fits; infer_instance

def nine : Word :=
  ![0,0,0,0,1,1,1,1,2,2,2,2,0,0,0,1,1,1,1,0,2,2,2,2,0,0,0,1,1,1,2,2,2]

end NeckGuard

open NeckGuard in
theorem necklace_guarded_rank_square :
    (∃ s, fits s ∧ open_necklace_cuts s = 9) ∧
    ∀ s, fits s → 9 ≤ open_necklace_cuts s := by
  constructor
  · exact ⟨nine,by decide +kernel⟩
  · intro s h
    by_contra! low
    have pin := pinned s (by omega) h.1
    refine impossible (s 3) (s 7) (s 11) (s 15) (s 19) (s 23) ?_ ?_ ?_ ?_ ?_ ?_ h.2
    · convert pin 0 using 2 <;> first | rfl | (apply Fin.ext; norm_num [owner])
    · convert pin 1 using 2 <;> first | rfl | (apply Fin.ext; norm_num [owner])
    · convert pin 2 using 2 <;> first | rfl | (apply Fin.ext; norm_num [owner])
    · convert pin 3 using 2 <;> first | rfl | (apply Fin.ext; norm_num [owner])
    · convert pin 4 using 2 <;> first | rfl | (apply Fin.ext; norm_num [owner])
    · convert pin 5 using 2 <;> first | rfl | (apply Fin.ext; norm_num [owner])
