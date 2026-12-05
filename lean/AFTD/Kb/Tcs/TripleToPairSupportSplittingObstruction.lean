import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.FinsetTransversalNumberSupportFormula
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.Support

/-!
# triple_to_pair_support_splitting_obstruction

Topic: combinatorics   Node: 91d14cd80fb2

Provenance: helper lemma. Finite obstruction to support simplification for arXiv:2612.00371v1, Conjecture 8.2.

Splitting a two-color triple-support class into three one-color pair-support classes can increase the minimal-transversal weight, even though every row retains size 10 and the transversal number remains two. The explicit four-row support profiles have weights 417/625 and 3641/5000.
-/

namespace TripleSplitObstruction
open Finset

def masks : List Nat := [1,2,4,8,3,6,10,12,14]
def oldCounts : List Nat := [9,7,8,8,1,0,0,0,2]
def newCounts : List Nat := [9,7,8,8,1,1,1,1,0]
def support (i : Fin 9) : Finset (Fin 4) :=
  univ.filter (fun j => (masks[i.val]! / 2^j.val) % 2 = 1)
def row (cs : List Nat) (j : Fin 4) : Finset (Fin 9 × Fin 10) :=
  univ.filter (fun x => x.2.val < cs[x.1.val]! ∧ j ∈ support x.1)
def family (cs : List Nat) : Finset (Finset (Fin 9 × Fin 10)) := univ.image (row cs)
end TripleSplitObstruction

open TripleSplitObstruction Finset

lemma triple_to_pair_support_splitting_obstruction_transversal_number_eq_two (cs : List Nat) (hcs : ∀ i : Fin 9, cs[i.val]! ≤ 10)
    (T_witness : Finset (Fin 9))
    (h_card : T_witness.card = 2)
    (h_pos : ∀ i ∈ T_witness, 0 < cs[i.val]!)
    (h_cov : ∀ j : Fin 4, ∃ i ∈ T_witness, j ∈ TripleSplitObstruction.support i) :
    finset_transversal_number (family cs) = 2 := by
  have hform := finset_transversal_number_support_formula 4 9 10 TripleSplitObstruction.support (fun i => cs[i.val]!) hcs univ
  have hfam : family cs = univ.image (fun j => (univ : Finset (Fin 9 × Fin 10)).filter (fun c => c.2.val < cs[c.1.val]! ∧ j ∈ TripleSplitObstruction.support c.1)) := rfl
  rw [hfam, hform]
  set S := {n : ℕ | ∃ T : Finset (Fin 9), T.card = n ∧ (∀ i ∈ T, 0 < cs[i.val]!) ∧ ∀ j ∈ (univ : Finset (Fin 4)), ∃ i ∈ T, j ∈ TripleSplitObstruction.support i}
  have h2 : 2 ∈ S := by
    exact ⟨T_witness, h_card, h_pos, fun j _ => h_cov j⟩
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow S) h2
  · apply le_csInf ⟨2, h2⟩
    rintro n ⟨T, rfl, -, hTcov⟩
    by_contra! hlt
    have hle1 : T.card ≤ 1 := by omega
    have hnocov : ∀ T : Finset (Fin 9), T.card ≤ 1 → ¬ (∀ j : Fin 4, ∃ i ∈ T, j ∈ TripleSplitObstruction.support i) := by decide
    exact hnocov T hle1 (fun j => hTcov j (mem_univ j))

instance triple_to_pair_support_splitting_obstruction_instDecidablePred :
    DecidablePred (fun T : Finset (Fin 9) =>
      ts1521_index_cover (univ : Finset (Fin 4)) TripleSplitObstruction.support T ∧
      ∀ i ∈ T, ¬ ts1521_index_cover (univ : Finset (Fin 4)) TripleSplitObstruction.support (T.erase i)) := by
  intro T
  unfold ts1521_index_cover
  infer_instance

def triple_to_pair_support_splitting_obstruction_minimalCovers : Finset (Finset (Fin 9)) :=
  (Finset.univ : Finset (Finset (Fin 9))).filter (fun T =>
    ts1521_index_cover (univ : Finset (Fin 4)) TripleSplitObstruction.support T ∧
    ∀ i ∈ T, ¬ ts1521_index_cover (univ : Finset (Fin 4)) TripleSplitObstruction.support (T.erase i))

def triple_to_pair_support_splitting_obstruction_fullMasksList : List (Finset (Fin 9)) :=
  [ {0, 8},
    {4, 7},
    {4, 8},
    {0, 1, 7},
    {0, 2, 6},
    {0, 3, 5},
    {0, 5, 6},
    {0, 5, 7},
    {0, 6, 7},
    {2, 3, 4},
    {2, 4, 6},
    {3, 4, 5},
    {4, 5, 6},
    {0, 1, 2, 3} ]

lemma triple_to_pair_support_splitting_obstruction_minimalCovers_eq :
    triple_to_pair_support_splitting_obstruction_minimalCovers = triple_to_pair_support_splitting_obstruction_fullMasksList.toFinset := by
  decide

lemma triple_to_pair_support_splitting_obstruction_filter_eq_minimalCovers :
    ((Finset.univ : Finset (Finset (Fin 9))).filter
      (fun T => (∀ j ∈ (univ : Finset (Fin 4)), ∃ i ∈ T, j ∈ TripleSplitObstruction.support i) ∧
        ∀ U ⊂ T, ¬ (∀ j ∈ (univ : Finset (Fin 4)), ∃ i ∈ U, j ∈ TripleSplitObstruction.support i))) =
    triple_to_pair_support_splitting_obstruction_minimalCovers := by
  apply filter_congr
  intro T _
  exact support_cover_minimal_iff_single_erasures (univ : Finset (Fin 4)) TripleSplitObstruction.support T

noncomputable def triple_to_pair_support_splitting_obstruction_term (cs : List ℕ) (T : Finset (Fin 9)) : ℝ :=
  ∏ i ∈ T, (((cs[i.val]! : ℕ) : ℝ) / 10)

lemma triple_to_pair_support_splitting_obstruction_term_2 (cs : List ℕ) (a b : Fin 9) (h : a ≠ b) :
    triple_to_pair_support_splitting_obstruction_term cs {a, b} =
      (((cs[a.val]! : ℕ) : ℝ) / 10) * (((cs[b.val]! : ℕ) : ℝ) / 10) := by
  dsimp [triple_to_pair_support_splitting_obstruction_term]
  rw [prod_insert (by simpa using h), prod_singleton]

lemma triple_to_pair_support_splitting_obstruction_term_3 (cs : List ℕ) (a b c : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triple_to_pair_support_splitting_obstruction_term cs {a, b, c} =
      (((cs[a.val]! : ℕ) : ℝ) / 10) * (((cs[b.val]! : ℕ) : ℝ) / 10) * (((cs[c.val]! : ℕ) : ℝ) / 10) := by
  dsimp [triple_to_pair_support_splitting_obstruction_term]
  rw [prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton, mul_assoc]

lemma triple_to_pair_support_splitting_obstruction_term_4 (cs : List ℕ) (a b c d : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    triple_to_pair_support_splitting_obstruction_term cs {a, b, c, d} =
      (((cs[a.val]! : ℕ) : ℝ) / 10) * (((cs[b.val]! : ℕ) : ℝ) / 10) * (((cs[c.val]! : ℕ) : ℝ) / 10) * (((cs[d.val]! : ℕ) : ℝ) / 10) := by
  dsimp [triple_to_pair_support_splitting_obstruction_term]
  rw [prod_insert (by simp [hab, hac, had]), prod_insert (by simp [hbc, hbd]), prod_insert (by simp [hcd]), prod_singleton, mul_assoc, mul_assoc]

lemma triple_to_pair_support_splitting_obstruction_old_sum_eval :
    (triple_to_pair_support_splitting_obstruction_fullMasksList.map (triple_to_pair_support_splitting_obstruction_term oldCounts)).sum =
      (417 : ℝ) / 625 := by
  dsimp [triple_to_pair_support_splitting_obstruction_fullMasksList, List.map, List.sum]
  rw [triple_to_pair_support_splitting_obstruction_term_2 oldCounts 0 8 (by decide),
      triple_to_pair_support_splitting_obstruction_term_2 oldCounts 4 7 (by decide),
      triple_to_pair_support_splitting_obstruction_term_2 oldCounts 4 8 (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 0 1 7 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 0 2 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 0 3 5 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 0 5 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 0 5 7 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 0 6 7 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 2 3 4 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 2 4 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 3 4 5 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 oldCounts 4 5 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_4 oldCounts 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num [oldCounts]

lemma triple_to_pair_support_splitting_obstruction_new_sum_eval :
    (triple_to_pair_support_splitting_obstruction_fullMasksList.map (triple_to_pair_support_splitting_obstruction_term newCounts)).sum =
      (3641 : ℝ) / 5000 := by
  dsimp [triple_to_pair_support_splitting_obstruction_fullMasksList, List.map, List.sum]
  rw [triple_to_pair_support_splitting_obstruction_term_2 newCounts 0 8 (by decide),
      triple_to_pair_support_splitting_obstruction_term_2 newCounts 4 7 (by decide),
      triple_to_pair_support_splitting_obstruction_term_2 newCounts 4 8 (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 0 1 7 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 0 2 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 0 3 5 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 0 5 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 0 5 7 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 0 6 7 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 2 3 4 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 2 4 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 3 4 5 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_3 newCounts 4 5 6 (by decide) (by decide) (by decide),
      triple_to_pair_support_splitting_obstruction_term_4 newCounts 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num [newCounts]

lemma triple_to_pair_support_splitting_obstruction_weight_eval (cs : List Nat) (hcs : ∀ i : Fin 9, cs[i.val]! ≤ 10) :
    uniform_minimal_transversal_weight 10 (family cs) =
      (triple_to_pair_support_splitting_obstruction_fullMasksList.map (triple_to_pair_support_splitting_obstruction_term cs)).sum := by
  have hform := uniform_transversal_weight_support_formula 4 9 10 TripleSplitObstruction.support
    (fun i => cs[i.val]!) hcs univ 10
  have hfam : family cs = univ.image (fun j => (univ : Finset (Fin 9 × Fin 10)).filter
    (fun c => c.2.val < cs[c.1.val]! ∧ j ∈ TripleSplitObstruction.support c.1)) := rfl
  rw [hfam, hform, triple_to_pair_support_splitting_obstruction_filter_eq_minimalCovers,
      triple_to_pair_support_splitting_obstruction_minimalCovers_eq]
  have hnodup : triple_to_pair_support_splitting_obstruction_fullMasksList.Nodup := by decide
  exact List.sum_toFinset (triple_to_pair_support_splitting_obstruction_term cs) hnodup

theorem triple_to_pair_support_splitting_obstruction :
    (∀ j : Fin 4, (TripleSplitObstruction.row TripleSplitObstruction.oldCounts j).card = 10 ∧
      (TripleSplitObstruction.row TripleSplitObstruction.newCounts j).card = 10) ∧
    finset_transversal_number (TripleSplitObstruction.family TripleSplitObstruction.oldCounts) = 2 ∧
    finset_transversal_number (TripleSplitObstruction.family TripleSplitObstruction.newCounts) = 2 ∧
    uniform_minimal_transversal_weight 10 (TripleSplitObstruction.family TripleSplitObstruction.oldCounts) = (417 : ℝ) / 625 ∧
    uniform_minimal_transversal_weight 10 (TripleSplitObstruction.family TripleSplitObstruction.newCounts) = (3641 : ℝ) / 5000 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · exact triple_to_pair_support_splitting_obstruction_transversal_number_eq_two
      TripleSplitObstruction.oldCounts (by decide) ({0, 8} : Finset (Fin 9)) (by decide) (by decide) (by decide)
  · exact triple_to_pair_support_splitting_obstruction_transversal_number_eq_two
      TripleSplitObstruction.newCounts (by decide) ({4, 7} : Finset (Fin 9)) (by decide) (by decide) (by decide)
  · rw [triple_to_pair_support_splitting_obstruction_weight_eval TripleSplitObstruction.oldCounts (by decide),
        triple_to_pair_support_splitting_obstruction_old_sum_eval]
  · rw [triple_to_pair_support_splitting_obstruction_weight_eval TripleSplitObstruction.newCounts (by decide),
        triple_to_pair_support_splitting_obstruction_new_sum_eval]
