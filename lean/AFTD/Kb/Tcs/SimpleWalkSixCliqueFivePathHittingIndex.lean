import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkIndexScaledMatrixExact
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_six_clique_five_path_hitting_index

Topic: graphs   Node: fd7f4fd8e078

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

The six-vertex clique with a five-vertex pendant path has hitting-time index 11950/3. A finite integer matrix verifies the grounded equations at scale three and gives an ordered maximum sum of 23900.
-/

open Finset

private abbrev ElevenV := Fin 5 ⊕ Fin 6

private def elevenAdj : ElevenV → ElevenV → Prop
  | .inl i,.inl j => i.val+1=j.val ∨ j.val+1=i.val
  | .inl i,.inr v => i.val=0 ∧ v=0
  | .inr v,.inl i => i.val=0 ∧ v=0
  | .inr v,.inr w => v≠w

private instance elevenDec : DecidableRel elevenAdj := by
  rintro (i|v) (j|w) <;> dsimp only [elevenAdj] <;> infer_instance

private def elevenCode : ElevenV → ℕ
  | .inl i => i.val
  | .inr v => 5+v.val

private def elevenNumbers : List (List ℕ) := [
  [0, 99, 204, 315, 432, 27, 52, 52, 52, 52, 52],
  [21, 0, 105, 216, 333, 48, 73, 73, 73, 73, 73],
  [36, 15, 0, 111, 228, 63, 88, 88, 88, 88, 88],
  [45, 24, 9, 0, 117, 72, 97, 97, 97, 97, 97],
  [48, 27, 12, 3, 0, 75, 100, 100, 100, 100, 100],
  [93, 192, 297, 408, 525, 0, 25, 25, 25, 25, 25],
  [108, 207, 312, 423, 540, 15, 0, 20, 20, 20, 20],
  [108, 207, 312, 423, 540, 15, 20, 0, 20, 20, 20],
  [108, 207, 312, 423, 540, 15, 20, 20, 0, 20, 20],
  [108, 207, 312, 423, 540, 15, 20, 20, 20, 0, 20],
  [108, 207, 312, 423, 540, 15, 20, 20, 20, 20, 0]]

private def elevenHit (x y : ElevenV) : ℕ :=
  (elevenNumbers.getD (elevenCode x) []).getD (elevenCode y) 0

private def elevenDegree (x : ElevenV) : ℕ := ((univ : Finset ElevenV).filter (elevenAdj x)).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem elevenMatrixCheck :
    (∀ x, elevenHit x x=0) ∧
    (∀ x y, x≠y → elevenDegree x*elevenHit x y = 3*elevenDegree x+
      ∑ z : ElevenV, if elevenAdj x z then elevenHit z y else 0) ∧
    (∑ x : ElevenV, ∑ y : ElevenV, max (elevenHit x y) (elevenHit y x))=23900 := by decide

theorem simple_walk_six_clique_five_path_hitting_index :
    simple_walk_hitting_time_index (tree_attach_pendant_path 5 (⊤ : SimpleGraph (Fin 6)) 0) = 11950/3 := by
  let G := tree_attach_pendant_path 5 (⊤ : SimpleGraph (Fin 6)) 0
  have hadj (x y : ElevenV) : G.Adj x y ↔ elevenAdj x y := by cases x <;> cases y <;> rfl
  letI : DecidableRel G.Adj := fun x y => decidable_of_iff (elevenAdj x y) (hadj x y).symm
  have hc : G.Connected := (tree_attach_pendant_path_geometry 5 (⊤ : SimpleGraph (Fin 6)) SimpleGraph.connected_top 0).1
  have hdeg (x : ElevenV) : G.degree x=elevenDegree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    unfold elevenDegree
    congr 1; ext z; simp only [mem_filter,mem_univ,true_and,hadj]
  obtain ⟨hz,hr,hnum⟩ := elevenMatrixCheck
  let Q := fun x y : ElevenV => (elevenHit x y:ℚ)
  have hrec (x y : ElevenV) (hne : x≠y) :
      (G.degree x:ℚ)*Q x y-(∑ v∈G.neighborFinset x,Q v y)=3*(G.degree x:ℚ) := by
    have hh : (elevenDegree x:ℚ)*Q x y=3*(elevenDegree x:ℚ)+
        ∑ z : ElevenV, if elevenAdj x z then Q z y else 0 := by
      dsimp only [Q]; exact_mod_cast hr x y hne
    simp only [hdeg,G.neighborFinset_eq_filter,sum_filter,hadj]
    linarith only [hh]
  have hh := simple_walk_index_scaled_matrix_exact G hc 3 (by norm_num) Q (fun y => by simp [Q,hz]) hrec
  have hsum : (∑ x : ElevenV, ∑ y : ElevenV, max (Q x y) (Q y x))=23900 := by
    dsimp only [Q]; exact_mod_cast hnum
  rw [hsum] at hh
  change simple_walk_hitting_time_index G = _
  linarith only [hh]
