import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.Support

/-!
# exposed_leaf_weight_factor_obstruction

Topic: combinatorics   Node: eeab9e177a38

Provenance: helper lemma. Finite obstruction to exposed-row induction for arXiv:2612.00371v1, Conjecture 8.2.

The weight of the full family with one exposed core row and one leaf can be less than (1-exp(-1)) times the weight of the unexposed core. There are eight unexposed core rows; all ten rows have 48 elements, the leaf is disjoint from those eight rows and meets the ninth. The exact weights are 32/81 and 7729/31104.
-/

namespace ExposedLeafObstruction
open Finset

def masks : List Nat := [385,129,290,276,91,109,142,240,768,512]
def counts : List Nat := [15,1,16,16,16,16,16,16,1,47]
def support (i : Fin 10) : Finset (Fin 10) :=
  univ.filter (fun j => (masks[i.val]! / 2^j.val) % 2 = 1)
def row (j : Fin 10) : Finset (Fin 10 × Fin 47) :=
  univ.filter (fun x => x.2.val < counts[x.1.val]! ∧ j ∈ support x.1)
def oldRows : Finset (Fin 10) := univ.filter (fun j => j.val < 8)
def family (J : Finset (Fin 10)) : Finset (Finset (Fin 10 × Fin 47)) := J.image row
end ExposedLeafObstruction

@[instance_reducible]
instance (J : Finset (Fin 10)) (T : Finset (Fin 10)) :
    Decidable (ts1521_index_cover J ExposedLeafObstruction.support T) :=
  decidable_of_iff (∀ j ∈ J, ∃ i ∈ T, j ∈ ExposedLeafObstruction.support i) Iff.rfl

@[instance_reducible]
instance exposed_leaf_old_instDecidablePred : DecidablePred fun T =>
  ts1521_index_cover ExposedLeafObstruction.oldRows ExposedLeafObstruction.support T ∧
    ∀ i ∈ T, ¬ts1521_index_cover ExposedLeafObstruction.oldRows ExposedLeafObstruction.support (T.erase i) :=
fun _ => id inferInstance

@[instance_reducible]
instance exposed_leaf_univ_instDecidablePred : DecidablePred fun T =>
  ts1521_index_cover Finset.univ ExposedLeafObstruction.support T ∧
    ∀ i ∈ T, ¬ts1521_index_cover Finset.univ ExposedLeafObstruction.support (T.erase i) :=
fun _ => id inferInstance

def exposed_leaf_oldRawCovers : List (List (Fin 10)) :=
  [[0, 4, 5], [0, 6, 7], [1, 4, 5], [1, 6, 7],
   [2, 4, 6], [2, 5, 7], [3, 4, 7], [3, 5, 6],
   [4, 5, 6], [4, 5, 7], [4, 6, 7], [5, 6, 7],
   [0, 2, 3, 4], [0, 2, 3, 5], [1, 2, 3, 4], [1, 2, 3, 5]]

def exposed_leaf_univRawCovers : List (List (Fin 10)) :=
  [[0, 4, 5, 8], [0, 4, 5, 9], [0, 6, 7, 8], [0, 6, 7, 9],
   [1, 4, 5, 8], [1, 6, 7, 8], [2, 4, 6, 8], [2, 4, 6, 9],
   [2, 5, 7, 8], [2, 5, 7, 9], [3, 4, 7, 8], [3, 4, 7, 9],
   [3, 5, 6, 8], [3, 5, 6, 9], [4, 5, 6, 8], [4, 5, 7, 8],
   [4, 6, 7, 8], [5, 6, 7, 8], [0, 2, 3, 4, 8], [0, 2, 3, 4, 9],
   [0, 2, 3, 5, 8], [0, 2, 3, 5, 9], [1, 2, 3, 4, 8], [1, 2, 3, 4, 9],
   [1, 2, 3, 5, 8], [1, 2, 3, 5, 9], [1, 2, 4, 5, 9], [1, 2, 6, 7, 9],
   [1, 3, 4, 5, 9], [1, 3, 6, 7, 9]]

noncomputable def exposed_leaf_prodTerm (T : Finset (Fin 10)) : ℝ :=
  ∏ i ∈ T, ((ExposedLeafObstruction.counts[i.val]! : ℕ) : ℝ) / 48

noncomputable def exposed_leaf_listTerm (T : List (Fin 10)) : ℝ :=
  (T.map (fun (i : Fin 10) => ((ExposedLeafObstruction.counts[i.val]! : ℕ) : ℝ) / 48)).prod

lemma exposed_leaf_oldRawCovers_nodup : ∀ T ∈ exposed_leaf_oldRawCovers, T.Nodup := by decide
lemma exposed_leaf_oldRawCovers_mapped_nodup : (exposed_leaf_oldRawCovers.map List.toFinset).Nodup := by decide

lemma exposed_leaf_univRawCovers_nodup : ∀ T ∈ exposed_leaf_univRawCovers, T.Nodup := by decide
lemma exposed_leaf_univRawCovers_mapped_nodup : (exposed_leaf_univRawCovers.map List.toFinset).Nodup := by decide

def exposed_leaf_oldMinCovers : Finset (Finset (Fin 10)) :=
  {T | ts1521_index_cover ExposedLeafObstruction.oldRows ExposedLeafObstruction.support T ∧
       ∀ i ∈ T, ¬ts1521_index_cover ExposedLeafObstruction.oldRows ExposedLeafObstruction.support (T.erase i)}

def exposed_leaf_univMinCovers : Finset (Finset (Fin 10)) :=
  {T | ts1521_index_cover Finset.univ ExposedLeafObstruction.support T ∧
       ∀ i ∈ T, ¬ts1521_index_cover Finset.univ ExposedLeafObstruction.support (T.erase i)}

theorem exposed_leaf_old_min_eq : exposed_leaf_oldMinCovers = (exposed_leaf_oldRawCovers.map List.toFinset).toFinset := by
  decide

theorem exposed_leaf_univ_min_eq : exposed_leaf_univMinCovers = (exposed_leaf_univRawCovers.map List.toFinset).toFinset := by
  decide

lemma exposed_leaf_counts_le : ∀ (i : Fin 10), ExposedLeafObstruction.counts[i.val]! ≤ 47 := by decide

lemma exposed_leaf_old_sum_eq :
  ∑ T ∈ (exposed_leaf_oldRawCovers.map List.toFinset).toFinset, exposed_leaf_prodTerm T =
    (exposed_leaf_oldRawCovers.map exposed_leaf_listTerm).sum := by
  rw [List.sum_toFinset exposed_leaf_prodTerm exposed_leaf_oldRawCovers_mapped_nodup]
  rw [List.map_map]
  refine congrArg List.sum ?_
  apply List.map_congr_left
  intro T hT
  exact List.prod_toFinset (fun (i : Fin 10) => ((ExposedLeafObstruction.counts[i.val]! : ℕ) : ℝ) / 48)
    (exposed_leaf_oldRawCovers_nodup T hT)

lemma exposed_leaf_univ_sum_eq :
  ∑ T ∈ (exposed_leaf_univRawCovers.map List.toFinset).toFinset, exposed_leaf_prodTerm T =
    (exposed_leaf_univRawCovers.map exposed_leaf_listTerm).sum := by
  rw [List.sum_toFinset exposed_leaf_prodTerm exposed_leaf_univRawCovers_mapped_nodup]
  rw [List.map_map]
  refine congrArg List.sum ?_
  apply List.map_congr_left
  intro T hT
  exact List.prod_toFinset (fun (i : Fin 10) => ((ExposedLeafObstruction.counts[i.val]! : ℕ) : ℝ) / 48)
    (exposed_leaf_univRawCovers_nodup T hT)

theorem exposed_leaf_old_weight :
    uniform_minimal_transversal_weight 48 (ExposedLeafObstruction.family ExposedLeafObstruction.oldRows) = (32 : ℝ) / 81 := by
  have hform := uniform_transversal_weight_support_formula 10 10 47 ExposedLeafObstruction.support
    (fun i => ExposedLeafObstruction.counts[i.val]!) exposed_leaf_counts_le ExposedLeafObstruction.oldRows 48
  have hfam : ExposedLeafObstruction.family ExposedLeafObstruction.oldRows =
      ExposedLeafObstruction.oldRows.image (fun j => (Finset.univ : Finset (Fin 10 × Fin 47)).filter
        (fun (c : Fin 10 × Fin 47) => c.2.val < ExposedLeafObstruction.counts[c.1.val]! ∧ j ∈ ExposedLeafObstruction.support c.1)) := rfl
  rw [hfam, hform]
  have hfilter : (Finset.univ.filter (fun (T : Finset (Fin 10)) =>
      (∀ j ∈ ExposedLeafObstruction.oldRows, ∃ i ∈ T, j ∈ ExposedLeafObstruction.support i) ∧
      ∀ U ⊂ T, ¬ (∀ j ∈ ExposedLeafObstruction.oldRows, ∃ i ∈ U, j ∈ ExposedLeafObstruction.support i))) =
      exposed_leaf_oldMinCovers :=
    Finset.filter_congr fun T _ =>
      support_cover_minimal_iff_single_erasures ExposedLeafObstruction.oldRows ExposedLeafObstruction.support T
  rw [hfilter, exposed_leaf_old_min_eq]
  change ∑ T ∈ (exposed_leaf_oldRawCovers.map List.toFinset).toFinset, exposed_leaf_prodTerm T = (32 : ℝ) / 81
  rw [exposed_leaf_old_sum_eq]
  unfold exposed_leaf_oldRawCovers exposed_leaf_listTerm ExposedLeafObstruction.counts
  norm_num

theorem exposed_leaf_univ_weight :
    uniform_minimal_transversal_weight 48 (ExposedLeafObstruction.family Finset.univ) = (7729 : ℝ) / 31104 := by
  have hform := uniform_transversal_weight_support_formula 10 10 47 ExposedLeafObstruction.support
    (fun i => ExposedLeafObstruction.counts[i.val]!) exposed_leaf_counts_le Finset.univ 48
  have hfam : ExposedLeafObstruction.family Finset.univ =
      Finset.univ.image (fun j => (Finset.univ : Finset (Fin 10 × Fin 47)).filter
        (fun (c : Fin 10 × Fin 47) => c.2.val < ExposedLeafObstruction.counts[c.1.val]! ∧ j ∈ ExposedLeafObstruction.support c.1)) := rfl
  rw [hfam, hform]
  have hfilter : (Finset.univ.filter (fun (T : Finset (Fin 10)) =>
      (∀ j ∈ Finset.univ, ∃ i ∈ T, j ∈ ExposedLeafObstruction.support i) ∧
      ∀ U ⊂ T, ¬ (∀ j ∈ Finset.univ, ∃ i ∈ U, j ∈ ExposedLeafObstruction.support i))) =
      exposed_leaf_univMinCovers :=
    Finset.filter_congr fun T _ =>
      support_cover_minimal_iff_single_erasures Finset.univ ExposedLeafObstruction.support T
  rw [hfilter, exposed_leaf_univ_min_eq]
  change ∑ T ∈ (exposed_leaf_univRawCovers.map List.toFinset).toFinset, exposed_leaf_prodTerm T = (7729 : ℝ) / 31104
  rw [exposed_leaf_univ_sum_eq]
  unfold exposed_leaf_univRawCovers exposed_leaf_listTerm ExposedLeafObstruction.counts
  norm_num

theorem exposed_leaf_weight_factor_obstruction :
    (∀ j : Fin 10, (ExposedLeafObstruction.row j).card = 48) ∧
    (∀ j ∈ ExposedLeafObstruction.oldRows, Disjoint (ExposedLeafObstruction.row j) (ExposedLeafObstruction.row ⟨9, by decide⟩)) ∧
    ((ExposedLeafObstruction.row ⟨8, by decide⟩) ∩ (ExposedLeafObstruction.row ⟨9, by decide⟩)).Nonempty ∧
    uniform_minimal_transversal_weight 48 (ExposedLeafObstruction.family ExposedLeafObstruction.oldRows) = (32 : ℝ) / 81 ∧
    uniform_minimal_transversal_weight 48 (ExposedLeafObstruction.family Finset.univ) = (7729 : ℝ) / 31104 ∧
    uniform_minimal_transversal_weight 48 (ExposedLeafObstruction.family Finset.univ) <
      (1 - Real.exp (-1)) * uniform_minimal_transversal_weight 48 (ExposedLeafObstruction.family ExposedLeafObstruction.oldRows) := by
  refine ⟨by decide, by decide, by decide, exposed_leaf_old_weight, exposed_leaf_univ_weight, ?_⟩
  rw [exposed_leaf_univ_weight, exposed_leaf_old_weight]
  num_ineq
