import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# bipartite_star_weight_averaging_obstruction

Topic: combinatorics   Node: b9ab17a4c73c

Provenance: helper lemma. Finite obstruction to matrix smoothing for arXiv:2612.00371v1, Conjecture 8.2.

For a doubly stochastic three-by-three shared-color incidence matrix, averaging with a simultaneous row and column permutation can increase the full minimal-transversal weight. The two six-row eight-uniform support profiles have respective weights 5/8 and 2563/4096.
-/

namespace StarAveragingObstruction
open Finset

def oldCounts : List Nat := [0,0,8,2,6,0,6,2,0]
def newCounts : List Nat := [1,0,7,1,7,0,6,1,1]
def support (i : Fin 9) : Finset (Fin 6) :=
  univ.filter (fun j => j.val = i.val / 3 ∨ j.val = 3 + i.val % 3)
def row (cs : List Nat) (j : Fin 6) : Finset (Fin 9 × Fin 8) :=
  univ.filter (fun x => x.2.val < cs[x.1.val]! ∧ j ∈ support x.1)
def family (cs : List Nat) : Finset (Finset (Fin 9 × Fin 8)) := univ.image (row cs)
end StarAveragingObstruction

open StarAveragingObstruction

noncomputable def bipartite_star_weight_averaging_obstruction_prod_term (cs : List Nat) (T : Finset (Fin 9)) : ℝ :=
  ∏ i ∈ T, ((cs[i.val]! : ℕ) : ℝ) / 8

noncomputable def bipartite_star_weight_averaging_obstruction_list_term (cs : List Nat) (T : List (Fin 9)) : ℝ :=
  (T.map (fun i => ((cs[i.val]! : ℕ) : ℝ) / 8)).prod

def bipartite_star_weight_averaging_obstruction_isCover (T : Finset (Fin 9)) : Prop :=
  ts1521_index_cover (Finset.univ : Finset (Fin 6)) StarAveragingObstruction.support T

instance (T : Finset (Fin 9)) : Decidable (bipartite_star_weight_averaging_obstruction_isCover T) :=
  inferInstanceAs (Decidable (∀ j ∈ (Finset.univ : Finset (Fin 6)), ∃ i ∈ T, j ∈ StarAveragingObstruction.support i))

def bipartite_star_weight_averaging_obstruction_isMinimalCover (T : Finset (Fin 9)) : Prop :=
  bipartite_star_weight_averaging_obstruction_isCover T ∧ ∀ i ∈ T, ¬ bipartite_star_weight_averaging_obstruction_isCover (T.erase i)

instance (T : Finset (Fin 9)) : Decidable (bipartite_star_weight_averaging_obstruction_isMinimalCover T) :=
  inferInstanceAs (Decidable (_ ∧ _))

def bipartite_star_weight_averaging_obstruction_minimalCovers : Finset (Finset (Fin 9)) :=
  Finset.univ.filter bipartite_star_weight_averaging_obstruction_isMinimalCover

def bipartite_star_weight_averaging_obstruction_rawCovers : List (List (Fin 9)) := [
  [0, 4, 8], [0, 5, 7], [1, 3, 8], [1, 5, 6], [2, 3, 7], [2, 4, 6],
  [0, 1, 5, 8], [0, 2, 4, 7], [0, 3, 7, 8], [0, 4, 5, 6],
  [1, 2, 3, 6], [1, 3, 5, 7], [1, 4, 6, 8], [2, 3, 4, 8], [2, 5, 6, 7]
]

def bipartite_star_weight_averaging_obstruction_S_finset : Finset (Finset (Fin 9)) :=
  (bipartite_star_weight_averaging_obstruction_rawCovers.map List.toFinset).toFinset

lemma bipartite_star_weight_averaging_obstruction_min_eq :
    bipartite_star_weight_averaging_obstruction_minimalCovers = bipartite_star_weight_averaging_obstruction_S_finset := by decide

lemma bipartite_star_weight_averaging_obstruction_rawCovers_nodup :
    ∀ T ∈ bipartite_star_weight_averaging_obstruction_rawCovers, List.Nodup T := by decide

lemma bipartite_star_weight_averaging_obstruction_map_prod_eq_list (cs : List Nat) :
    (bipartite_star_weight_averaging_obstruction_rawCovers.map
      (fun T => bipartite_star_weight_averaging_obstruction_prod_term cs T.toFinset)) =
    bipartite_star_weight_averaging_obstruction_rawCovers.map
      (bipartite_star_weight_averaging_obstruction_list_term cs) := by
  apply List.map_congr_left
  intro T hT
  exact List.prod_toFinset (fun i : Fin 9 => ((cs[i.val]! : ℕ) : ℝ) / 8)
    (bipartite_star_weight_averaging_obstruction_rawCovers_nodup T hT)

lemma bipartite_star_weight_averaging_obstruction_sum_S_finset (cs : List Nat) :
    ∑ T ∈ bipartite_star_weight_averaging_obstruction_S_finset,
      bipartite_star_weight_averaging_obstruction_prod_term cs T =
    (bipartite_star_weight_averaging_obstruction_rawCovers.map
      (bipartite_star_weight_averaging_obstruction_list_term cs)).sum := by
  have h_nodup : (bipartite_star_weight_averaging_obstruction_rawCovers.map List.toFinset).Nodup := by decide
  change ∑ T ∈ (bipartite_star_weight_averaging_obstruction_rawCovers.map List.toFinset).toFinset,
    bipartite_star_weight_averaging_obstruction_prod_term cs T = _
  rw [List.sum_toFinset (fun T => bipartite_star_weight_averaging_obstruction_prod_term cs T) h_nodup]
  rw [List.map_map]
  change (bipartite_star_weight_averaging_obstruction_rawCovers.map
    (fun T => bipartite_star_weight_averaging_obstruction_prod_term cs T.toFinset)).sum = _
  rw [bipartite_star_weight_averaging_obstruction_map_prod_eq_list]

lemma bipartite_star_weight_averaging_obstruction_filter_eq_minimalCovers :
    (Finset.univ : Finset (Finset (Fin 9))).filter
      (fun T => (∀ j ∈ (Finset.univ : Finset (Fin 6)), ∃ i ∈ T, j ∈ StarAveragingObstruction.support i) ∧
        ∀ U ⊂ T, ¬ (∀ j ∈ (Finset.univ : Finset (Fin 6)), ∃ i ∈ U, j ∈ StarAveragingObstruction.support i)) =
    bipartite_star_weight_averaging_obstruction_minimalCovers := by
  apply Finset.filter_congr
  intro T _
  exact support_cover_minimal_iff_single_erasures Finset.univ StarAveragingObstruction.support T

lemma bipartite_star_weight_averaging_obstruction_weight_eq (cs : List Nat) (hcs : ∀ i : Fin 9, cs[i.val]! ≤ 8) :
    uniform_minimal_transversal_weight 8 (family cs) =
      (bipartite_star_weight_averaging_obstruction_rawCovers.map
        (bipartite_star_weight_averaging_obstruction_list_term cs)).sum := by
  have h_formula := uniform_transversal_weight_support_formula 6 9 8 StarAveragingObstruction.support
    (fun i => cs[i.val]!) hcs Finset.univ 8
  have h_fam : family cs = Finset.image (fun j => (Finset.univ : Finset (Fin 9 × Fin 8)).filter
      (fun c => c.2.val < cs[c.1.val]! ∧ j ∈ StarAveragingObstruction.support c.1)) Finset.univ := rfl
  rw [h_fam, h_formula]
  rw [bipartite_star_weight_averaging_obstruction_filter_eq_minimalCovers]
  rw [bipartite_star_weight_averaging_obstruction_min_eq]
  exact bipartite_star_weight_averaging_obstruction_sum_S_finset cs

theorem bipartite_star_weight_averaging_obstruction :
    (∀ j : Fin 6, (StarAveragingObstruction.row StarAveragingObstruction.oldCounts j).card = 8 ∧
      (StarAveragingObstruction.row StarAveragingObstruction.newCounts j).card = 8) ∧
    uniform_minimal_transversal_weight 8 (StarAveragingObstruction.family StarAveragingObstruction.oldCounts) = (5 : ℝ) / 8 ∧
    uniform_minimal_transversal_weight 8 (StarAveragingObstruction.family StarAveragingObstruction.newCounts) = (2563 : ℝ) / 4096 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [bipartite_star_weight_averaging_obstruction_weight_eq oldCounts (by decide)]
    unfold bipartite_star_weight_averaging_obstruction_rawCovers
      bipartite_star_weight_averaging_obstruction_list_term oldCounts
    norm_num
  · rw [bipartite_star_weight_averaging_obstruction_weight_eq newCounts (by decide)]
    unfold bipartite_star_weight_averaging_obstruction_rawCovers
      bipartite_star_weight_averaging_obstruction_list_term newCounts
    norm_num
